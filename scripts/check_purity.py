#!/usr/bin/env python3
"""Static purity gate and kernel axiom-output checker for nicolian-theory-lean.

Usage:
    python3 scripts/check_purity.py                  # static scan of Nicolian/**/*.lean
    python3 scripts/check_purity.py --audit-log FILE # also verify `#print axioms` output
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "Nicolian"

# Tokens forbidden anywhere in active Lean code (outside comments/docstrings).
FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (nested) and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def check_sources() -> list[str]:
    errors: list[str] = []
    lean_files = sorted(LEAN_DIR.rglob("*.lean")) + [ROOT / "Nicolian.lean"]
    for path in lean_files:
        if not path.is_file():
            continue
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for label, pat in FORBIDDEN_PATTERNS:
            for match in pat.finditer(cleaned):
                line_no = cleaned[: match.start()].count("\n") + 1
                rel = path.relative_to(ROOT)
                errors.append(f"{rel}:{line_no}: forbidden token '{label}'")
    return errors


def check_audit_log(log_path: Path) -> list[str]:
    errors: list[str] = []
    text = log_path.read_text(encoding="utf-8")
    checked = 0
    for line in text.splitlines():
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]\s*$", line.strip())
        if m_dep:
            checked += 1
            thm = m_dep.group(1)
            axioms = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if bad:
                errors.append(f"{thm}: disallowed axioms {bad}")
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", line.strip())
        if m_none:
            checked += 1
    if checked == 0:
        errors.append(f"{log_path}: no `#print axioms` entries found")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean 4 proof purity and axiom output.")
    parser.add_argument("--audit-log", type=Path, default=None, help="Captured output of AxiomAudit.lean")
    args = parser.parse_args()

    errors = check_sources()
    if args.audit_log is not None:
        errors.extend(check_audit_log(args.audit_log))

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    print("OK: zero sorry/admit/axiom/native_decide/unsafe detected.")
    if args.audit_log is not None:
        print("OK: all audited theorems use only standard Lean axioms (or none).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
