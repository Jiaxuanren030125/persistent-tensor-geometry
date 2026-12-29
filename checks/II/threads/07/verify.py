"""R2/07. Run with Python 3.10+ and no packages. No files are written.

By default run the finite encoding and reduction checks offline.
--pdf PATH optionally checks the supplied manuscript bytes. --online also
reads pinned public references. Neither option verifies asymptotic theorems.
"""
import argparse
import hashlib
import itertools as it
import json
import re
from pathlib import Path
from urllib.request import urlopen


PIN = "0364b3e06d1c3b91010358658966a9ae79491f15"
OLD = "7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a"
REPLAY = "unaltuzun/exponential-time-hypothesis-verify/a775e22cf311787b940577bb5378b4ce7b70b58c"
PAPER = "preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf"
PDF_SHA = "5b1612dc2eebb2cad5b4cbe62d1fed2982f01ab1908c26f70010a651487e8123"
TARGET = "OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat"
CHALLENGE = "ComparatorChallenges/SubexponentialSAT"
SOLUTION = "OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/Final.lean"
FILES = {
    CHALLENGE + ".lean": "4183b2057cff350d66848215ff7167196dfc20e1891b598fdddea59077a76685",
    CHALLENGE + ".json": "debbfdc9c01104d2369be80da5180978275106df8b685f693fba7ce7da7c5b19",
    SOLUTION: "040360a8465957622d934e5f1bb4f2cce8dab950e78f52033fbf70da493184f5",
}


def check_pdf(path):
    pdf = path.read_bytes()
    assert len(pdf) == 887884 and hashlib.sha256(pdf).hexdigest() == PDF_SHA
    blob = hashlib.sha1(b"blob %d\0" % len(pdf) + pdf).hexdigest()
    assert blob == "0503566e95bc587a4076573a45132d97531b8ba6"
    print("Local PDF matches the published Git blob and SHA-256.")


def online():
    def read(path):
        with urlopen("https://raw.githubusercontent.com/" + path, timeout=25) as response:
            return response.read()

    assert hashlib.sha256(read(f"openai/math/{PIN}/{PAPER}")).hexdigest() == PDF_SHA
    for rev in (OLD, PIN):
        data = {}
        for path, digest in FILES.items():
            raw = read(f"openai/math/{rev}/lean/{path}")
            assert hashlib.sha256(raw).hexdigest() == digest, (rev, path)
            data[path] = raw.decode("utf-8")
        config = json.loads(data[CHALLENGE + ".json"])
        assert config["theorem_names"] == [TARGET]
        assert config["enable_nanoda"] is False
        assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
        spec = data[CHALLENGE + ".lean"].splitlines()[193:217]
        assert spec[0].startswith("theorem exact_count_and_sat ")
        assert spec == data[SOLUTION].splitlines()[73:97]
    # At the current pin, also compare each explicit definition as source text.
    # StatementScale uses a noncomputable section instead of two local modifiers.
    # This does not compare the terms after elaboration or replace the kernel.
    modules = ("BinaryArithmetic", "SAT", "Encoding", "Computation",
               "SqrtLog/StatementScale", "SqrtLogSpace/EncodingBounds",
               "SqrtLogSpace/VisitedTape")
    sources = [read(f"openai/math/{PIN}/lean/OAI/Algorithms/SubexponentialSAT/{m}.lean").decode()
               for m in modules]
    blocks = re.findall(r"^(?:noncomputable )?((?:def|abbrev|structure|inductive) [^\n]*(?:\n[ \t]+[^\n]*)*)",
                        data[CHALLENGE + ".lean"], re.MULTILINE)
    assert len(blocks) == 35
    for block in blocks:
        assert any(block + "\n" in source for source in sources), block
    print(f"All {len(blocks)} challenge definition bodies located in the current solution sources.")
    assert read(REPLAY + "/logs/vm/vm-math-rev.txt").decode().strip() == OLD
    hashes = dict(reversed(line.split()) for line in read(REPLAY + "/logs/vm/vm-hashes.txt").decode().splitlines())
    assert hashes == FILES
    log = read(REPLAY + "/logs/vm/comparator.log").decode()
    assert f"'{TARGET}' depends on axioms: [propext, Classical.choice, Quot.sound]" in " ".join(log.split())
    assert "Lean default kernel accepts the solution" in log and "status=0/SUCCESS" in log
    print("Pinned paper, three files at both commits, signature, configuration and saved receipt match.")


def canonical_check():
    # A string of zeroes and ones represents a List Bool. Literal labels use
    # the Lean code 2*j + polarity. Clauses and formulae are duplicate-free.
    def nat(x):
        return "1" * x + "0"

    def seq(words):
        return "".join("1" + "".join("1" + b for b in word) + "0" for word in words) + "0"

    checked = 0
    encodings = set()
    for n in range(3):
        clauses = sorted(c for r in range(3) for c in it.combinations(range(2*n), r))
        for mask in range(1 << len(clauses)):
            f = [c for j, c in enumerate(clauses) if mask >> j & 1]
            word = nat(n) + seq(seq(map(nat, c)) for c in f)
            length = n + 2 + 4*len(f) + sum(4*x + 8 for c in f for x in c)
            assert len(word) == length and word not in encodings
            assert length + 1 <= (8*2 + 7) * (n + len(f) + 1)**2
            encodings.add(word)
            checked += 1
    print(f"Canonical lengths, uniqueness and upper bound verified on {checked} width-at-most-two formulae.")


def x3c(f):
    # Nonempty clauses, one to three signed literals each, repeated last
    # literal for padding. Per position, offsets 0,1,2,3 are a,b,false,true.
    lits = [x for c in f for x in c + (c[-1],) * (3-len(c))]
    var = sorted({abs(x) for x in lits})
    triples = []
    for x in var:
        pos = [j for j, lit in enumerate(lits) if abs(lit) == x]
        for j, nxt in zip(pos, pos[1:] + pos[:1]):
            triples.append((4*j, 4*j+1, 4*j+2))
            triples.append((4*j, 4*nxt+1, 4*j+3))
    for j in range(0, len(lits), 3):
        for bits in it.product((0, 1), repeat=3):
            if any(bits[u] == (lits[j+u] > 0) for u in range(3)):
                triples.append(tuple(4*(j+u) + 2 + bits[u] for u in range(3)))
    assert len(triples) == len(set(triples)) == 13*len(f)
    assert all(len(set(row)) == 3 for row in triples)
    return 12*len(f), triples, len(var)


def covers(universe, triples):
    rows = [[] for _ in range(universe)]
    for triple in triples:
        mask = sum(1 << j for j in triple)
        for j in triple:
            rows[j].append(mask)

    def visit(free):
        if not free:
            return 1
        j = (free & -free).bit_length() - 1
        return sum(visit(free ^ m) for m in rows[j] if free & m == m)

    return visit((1 << universe) - 1)


def reduction_check():
    clauses = [c for r in (1, 2, 3) for c in it.combinations_with_replacement((-2, -1, 1, 2), r)]
    checked = 0
    for m in range(1, 4):
        for f in it.combinations_with_replacement(clauses, m):
            universe, triples, v = x3c(f)
            sat = sum(all(any(bits[abs(x)-1] == (x > 0) for x in c) for c in f)
                      for bits in it.product((0, 1), repeat=2))
            assert sat == covers(universe, triples) * (1 << (2-v)), f
            checked += 1
    print(f"Exact SAT-to-cover counts, including unused variables, verified on {checked} clause multisets.")


def regular_cover_check():
    # This is the older reduction's source problem. Generate one 3-clause
    # and three binary exclusions per element, exactly as in Section 3.
    checked = 0
    for family in it.combinations(it.combinations(range(6), 3), 6):
        inc = [[j+1 for j, t in enumerate(family) if i in t] for i in range(6)]
        if any(len(group) != 3 for group in inc):
            continue
        clauses = inc + [[-a, -b] for group in inc for a, b in it.combinations(group, 2)]
        assert len(clauses) == 24
        sat = sum(all(any(bits[abs(x)-1] == (x > 0) for x in c) for c in clauses)
                  for bits in it.product((0, 1), repeat=6))
        assert sat == covers(6, family)
        checked += 1
    assert checked > 0
    print(f"Three-regular cover-to-CNF counts verified on all {checked} simple six-element instances.")


def line_check():
    # After the monochromatic block lemma, directly count all placements
    # of the distinct reds on a fixed block subset. Feasible slots for a
    # demand are nested. The common factorial for blue labels is divided out.
    k, checked = 2, 0
    triples = list(it.combinations(range(1, 3*k + 1), 3))
    demands = sorted((10*k + s*i for s in (-1, 1) for i in range(1, 3*k+1)), reverse=True)
    for p in (2, 3, 4):
        n = (p+1)*(6*k+1) + 6*p
        d = 65*k*p + 13*k + 2
        scale = 8*n + 1
        cutoff = scale*d + 2*n
        gap = scale*(d+1) - 2*(n-1) - cutoff
        assert gap == 4*n+3 and 4*(d+1)*gap >= cutoff
        for family in it.combinations(triples, p):
            if len(set().union(*family)) != 3*k:
                continue
            target = [65*k*j for j in range(p+1)]
            blocks = [[65*k*j+10*k+s*i for i in t for s in (-1, 1)] for j, t in enumerate(family)]
            choices = 0
            for selected in it.combinations(range(p), k):
                blue = target + [x for j, block in enumerate(blocks) if j not in selected for x in block]
                capacities = [min(abs(x-y) for y in blue) for j in selected for x in blocks[j]]
                ways = 1
                for j, r in enumerate(demands):
                    ways *= max(0, sum(c >= r for c in capacities) - j)
                choices += ways
            shifted = [tuple(i-1 for i in t) for t in family]
            assert choices == covers(3*k, shifted)
            checked += 1
    print(f"Red-placement multiplicities verified on {checked} covered six-element families after block selection.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true", help="also compare public files with the replication log")
    parser.add_argument("--pdf", type=Path, help="optional PDF for checking against the pinned upstream hash")
    args = parser.parse_args()
    if args.pdf is not None:
        check_pdf(args.pdf)
    canonical_check()
    reduction_check()
    regular_cover_check()
    line_check()
    if args.online:
        online()
