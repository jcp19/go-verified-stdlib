#!/usr/bin/env python3
"""Regression tests for triage_errors.py.  Run:  python3 -I test_triage_errors.py

The log excerpts are copied from this repository's own GitHub Actions runs of
Gobra (the CI timestamp in front of each line is kept, as it is in a raw CI log).
The first version of the parser was written against a log layout that was only
imagined, and it passed its own tests while swallowing the rest of every real log
into the first error's reason; these excerpts are what keeps that from recurring.
The message texts in the last class are the ones in Gobra's VerifierError.scala.
"""
import importlib.util
import os
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("triage_errors", os.path.join(HERE, "triage_errors.py"))
te = importlib.util.module_from_spec(spec)
spec.loader.exec_module(te)

TS = "2026-10-25T13:31:31.0021266Z "

# Loop invariant, then Gobra's own log lines and the CI epilogue. Nothing after the
# reason line may end up in the reason.
INVARIANT = [
    TS + "13:31:31.001 [ForkJoinPool-7-worker-4] ERROR viper.gobra.reporting.FileWriterReporter - Error at: "
    "</github/workspace/go-verified-stdlib/src/internal/bytealg/bytealg.go:240:12> Loop invariant might not be preserved. ",
    TS + "Assertion NoMatchBefore(qs, qsep, i-n+1) might not hold.",
    TS + "13:31:31.044 [thread-3] INFO viper.gobra.reporting.FileWriterReporter - chopped_progress_message(progress=5/5,taskId=4)",
    TS + "13:31:31.049 [thread-3] ERROR viper.gobra.Gobra - Gobra found 1 error.",
    TS + "Gobra action: verification took 363s",
    TS + "Post job cleanup.",
]

# A permission reason on a call's precondition.
PERMISSION = [
    TS + "19:11:52.619 [ForkJoinPool-3-worker-2] ERROR viper.gobra.reporting.FileWriterReporter - Error at: "
    "</github/workspace/go-verified-stdlib/src/container/list/list_test.gobra:439:2> "
    "Precondition of call checkListPointers(l, []*Element{e1, e3, e2, e4}) might not hold. ",
    TS + "Permission to es[k] might not suffice.",
    TS + "19:11:52.689 [thread-4] ERROR viper.gobra.Gobra - Gobra found 1 error.",
]

# Type errors: the source line and a caret follow, then a blank line (timestamp only).
TYPECHECK = [
    TS + "08:25:50.769 [thread-2] ERROR viper.gobra.reporting.FileWriterReporter - Error at: "
    "</github/workspace/src/container/ring/ring_test.gobra:117:31> "
    "/github/workspace/src/container/ring/ring_test.gobra:117:31:error: got unknown identifier prev",
    TS + "\t\tunfold counter{&n, &s}.Seen(prev)",
    TS + "                              ^",
    TS,
    TS + "08:25:50.770 [thread-2] ERROR viper.gobra.reporting.FileWriterReporter - Error at: "
    "</github/workspace/src/container/ring/ring_test.gobra:118:6> "
    "/github/workspace/src/container/ring/ring_test.gobra:118:6:error: got unknown identifier prev",
    TS + "\t\tcl(prev, v) as visit",
    TS + "     ^",
    TS,
    TS + "08:25:50.771 [thread-2] ERROR viper.gobra.Gobra - Gobra found 2 errors.",
]


def parse(lines):
    return te.parse(lines)


class RealLogs(unittest.TestCase):
    def test_reason_stops_at_gobras_next_log_line(self):
        records, claimed = parse(INVARIANT)
        self.assertEqual(claimed, 1)
        self.assertEqual(len(records), 1)
        r = records[0]
        self.assertEqual((r["line"], r["col"]), (240, 12))
        self.assertEqual(r["error_kind"], "invariant_preserve")
        self.assertEqual(r["reason"], "Assertion NoMatchBefore(qs, qsep, i-n+1) might not hold.")
        self.assertEqual(r["reason_kind"], "assertion_false")

    def test_permission_reason_wins_over_the_obligation(self):
        (r,), claimed = parse(PERMISSION)
        self.assertEqual((r["error_kind"], r["reason_kind"]), ("precondition", "permission"))
        self.assertEqual(r["section"], "3.11")

    def test_type_errors_are_their_own_class_and_keep_the_source_line(self):
        records, claimed = parse(TYPECHECK)
        self.assertEqual((len(records), claimed), (2, 2))
        for r in records:
            self.assertEqual(r["error_kind"], "typecheck")
            self.assertEqual(r["message"], "got unknown identifier prev")
            self.assertNotIn("^", r["reason"])
            self.assertNotIn("2026-", r["reason"])
        self.assertEqual(records[0]["reason"], "unfold counter{&n, &s}.Seen(prev)")

    def test_ci_timestamps_are_optional(self):
        plain = [l[len(TS):] for l in INVARIANT]
        self.assertEqual(parse(plain)[0][0]["reason"], parse(INVARIANT)[0][0]["reason"])


class Layouts(unittest.TestCase):
    def test_no_stream_errors_layout(self):
        # With --noStreamErrors Gobra prints "<n> errors" first, then "\t<pos> message" per error.
        lines = [
            "10:00:00.000 [main] ERROR viper.gobra.Gobra - Gobra found 1 error.",
            "10:00:00.001 [main] ERROR viper.gobra.Gobra - \t<src/p/f.go:7:3> Postcondition might not hold. ",
            "Assertion res > 0 might not hold.",
            "10:00:00.002 [main] INFO viper.gobra.Gobra - Writing report to /tmp/stats.json",
        ]
        (r,), claimed = parse(lines)
        self.assertEqual((r["error_kind"], r["reason"], claimed), ("postcondition", "Assertion res > 0 might not hold.", 1))

    def test_hand_copied_excerpt_without_angle_brackets(self):
        # How src/gobra/TOOLCHAIN.md quotes an error.
        excerpt = ["list_test.gobra:178:33 Inhale might fail.",
                   "                       Permission to {e1, e4, e3} might not suffice."]
        self.assertEqual(parse(excerpt)[0], [])
        (r,), _ = te.parse(excerpt, te.BARE_RE)
        self.assertEqual((r["error_kind"], r["reason_kind"]), ("inhale", "permission"))

    def test_compiler_output_is_not_mistaken_for_an_excerpt(self):
        (rec, _) = te.parse(["main.go:3:5: undefined: foo"], te.BARE_RE)
        self.assertEqual(rec, [])


class CountCheck(unittest.TestCase):
    def test_everything_parsed(self):
        self.assertEqual(te.check_count(2, 2), ([], 0))

    def test_clean_run(self):
        notes, status = te.check_count(0, 0)
        self.assertEqual(status, 0)
        self.assertIn("no errors", notes[0])

    def test_unreadable_log_is_not_reported_as_a_clean_run(self):
        notes, status = te.check_count(0, 3)
        self.assertEqual(status, 2)
        self.assertIn("none could be parsed", notes[0])

    def test_not_a_gobra_log(self):
        self.assertEqual(te.check_count(0, None)[1], 2)

    def test_some_errors_missing(self):
        notes, status = te.check_count(1, 3)
        self.assertEqual(status, 0)
        self.assertIn("3", notes[0])


class MessagesFromGobraSource(unittest.TestCase):
    """Message texts as VerifierError.scala builds them."""

    def kind(self, message):
        return te.classify(message, te.ERRORS)

    def test_extension_is_not_taken_for_its_inner_error(self):
        self.assertEqual(self.kind("Generated implementation proof (T implements I) failed. "
                                   "Precondition of call to implementation method might not hold"), "impl_proof")
        self.assertEqual(self.kind("Generated implementation proof (T implements I) failed. "
                                   "Postcondition of interface method might not hold"), "impl_proof")

    def test_range_messages_in_either_case(self):
        for m in ("Length of range expression 'xs' might be 0",
                  "Might not have read permission to range expression",
                  "Range expression should be immutable inside the loop body"):
            self.assertEqual(self.kind(m), "range_expr", m)

    def test_plain_obligations(self):
        for m, k in (("Assert might fail", "assert"), ("Postcondition might not hold", "postcondition"),
                     ("Precondition of call f(x) might not hold", "precondition"),
                     ("Postcondition of spec S might not hold", "spec_postcondition"),
                     ("Loop invariant might not be established", "invariant_establish"),
                     ("Fold might fail", "fold"), ("Unfold might fail", "unfold"),
                     ("Expression may cause integer overflow", "overflow"),
                     ("Refute statement failed. Assertion is either unreachable or it always holds", "refute")):
            self.assertEqual(self.kind(m), k, m)

    def test_uncaught_error_text_starts_on_the_next_line(self):
        lines = ["10:00:00.000 [main] ERROR viper.gobra.reporting.FileWriterReporter - Error at: <src/p/f.go:9:1> ",
                 "Encountered an unexpected Viper error. This is a bug. The following information is for debugging purposes:",
                 "  something"]
        (r,), _ = parse(lines)
        self.assertEqual(r["error_kind"], "uncaught")

    def test_reasons(self):
        for m, k in (("Permission to x.f might not suffice.", "permission"),
                     ("Assertion a == b might not hold.", "assertion_false"),
                     ("Assertion a == b definitely holds.", "refutation_true"),
                     ("Index i into s might exceed sequence length.", "seq_index_high"),
                     ("Quantified resource acc(&s[i]) might not be injective.", "qp_not_injective"),
                     ("The receiver might be nil", "nil_receiver"),
                     ("Termination measure might not decrease.", "measure_decrease")):
            self.assertEqual(te.classify(m, te.REASONS), k, m)


if __name__ == "__main__":
    unittest.main()
