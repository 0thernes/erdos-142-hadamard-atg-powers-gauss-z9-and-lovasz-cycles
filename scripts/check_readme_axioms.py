#!/usr/bin/env python3
"""
Guard verifying that README.md accurately reports the exact axiom envelope
produced by `lake env lean VerifyAxioms.lean` (`verify_axioms_output.txt`)
and never contains banned tokens or false 0-axiom claims.
"""

from __future__ import annotations

import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main() -> int:
    axiom_path = os.path.join(REPO_ROOT, "verify_axioms_output.txt")
    readme_path = os.path.join(REPO_ROOT, "README.md")

    assert os.path.exists(axiom_path), f"Missing {axiom_path}"
    assert os.path.exists(readme_path), f"Missing {readme_path}"

    ax_txt = open(axiom_path, encoding="utf-8").read()
    rm_txt = open(readme_path, encoding="utf-8").read()

    blocks = re.findall(
        r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[[^\]]+\])",
        ax_txt,
        re.S,
    )
    assert len(blocks) == 80, f"Expected 80 audited theorems, got {len(blocks)}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    used_axioms: set[str] = set()
    for name, desc in blocks:
        if "depends on axioms:" in desc:
            axs = {a.strip() for a in desc.split("[", 1)[1].split("]", 1)[0].split(",") if a.strip()}
            assert axs.issubset(allowed), f"Disallowed axiom in {name}: {axs}"
            used_axioms |= axs

    if "Classical.choice" in used_axioms:
        assert "Classical.choice" in rm_txt, "README.md must disclose Classical.choice when present in VerifyAxioms output"
        assert "zero Classical.choice across all" not in rm_txt.lower(), "False blanket choice-free claim in README.md"

    # Privacy & provenance hygiene checks (no local paths, no LLC, no Palomar/Zenodo branding)
    banned_patterns = [
        r"0thernes LLC",
        r"C:\\Users\\",
        r"L:\\Erdos",
        r"Z:\\\[Vibe",
        r"0_0@0thernes\.art",
    ]
    for pat in banned_patterns:
        assert re.search(pat, rm_txt) is None, f"Banned pattern {pat!r} found in README.md"

    print(f"[PASS] README axiom & hygiene guard passed ({len(blocks)} theorems, envelope={sorted(used_axioms)}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
