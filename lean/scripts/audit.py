#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Static hygiene audit for RadiationReaction."""
from pathlib import Path
import json
import re
import sys

LEAN_DIR = Path(__file__).resolve().parent.parent
FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|public\s+|protected\s+)?axiom\b", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
]


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def main() -> int:
    errors: list[str] = []
    for path in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        rel = path.relative_to(LEAN_DIR)
        is_challenge = rel.name == "RegistryChallenge.lean"
        code = strip_comments(path.read_text(encoding="utf-8"))
        for label, rx in FORBIDDEN:
            if label == "sorry" and is_challenge:
                continue
            if rx.search(code):
                errors.append(f"{rel}: forbidden token `{label}`")

    comp_path = LEAN_DIR / "comparator.json"
    if not comp_path.is_file():
        errors.append("Missing comparator.json")
    else:
        comp = json.loads(comp_path.read_text(encoding="utf-8"))
        thms = comp.get("theorem_names", [])
        if len(thms) != 20:
            errors.append(f"Expected 20 theorem_names in comparator.json, got {len(thms)}")

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print("OK: RadiationReaction static audit passed (0 forbidden tokens, 20 compared theorems).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
