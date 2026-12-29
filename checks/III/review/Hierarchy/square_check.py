"""Test intrinsic square extraction with two nonsplit cubics over F_2."""
from random import Random


def split(pairs):
    """Echelon basis of images with lifts, and tags of dependent combinations."""
    pivots, kernel = {}, []
    for image, tag in pairs:
        while image:
            i = image.bit_length()
            if i not in pivots:
                pivots[i] = image, tag
                break
            row, witness = pivots[i]
            image ^= row
            tag ^= witness
        else:
            kernel.append(tag)
    return pivots, kernel


def lift(v, pivots):
    result = 0
    while v:
        row, witness = pivots[v.bit_length()]
        v ^= row
        result ^= witness
    return result


def square(j, a, b, pad, rng):
    # Columns of a pair with j copies of P, and cubic multiplicities a,b.
    A, B = [], []
    for _ in range(j):
        u = 1 << len(A)
        A += [2*u, 0, 0]
        B += [4*u, 0, 0]
    for tail in [0b011]*a + [0b101]*b:
        u = 1 << (len(A) + 3)
        A += [u, 2*u, 4*u, 0, 0, 0]
        B += [2*u, 4*u, tail*u, 0, 0, 0]
    n = len(A) + pad
    d = n*n
    A += [0]*pad
    B += [0]*pad
    eye = [1 << i for i in range(n)]
    arms = [eye, [x << n for x in eye]]
    arms.extend([x ^ (y << n) for x, y in zip(eye, T)] for T in (eye, A, B))
    cols = []
    for arm in arms:
        block = [sum(y << (i*2*n) for i in range(2*n) if x >> i & 1)
                 for x in arm for y in arm]
        for _ in range(3*d):
            p, q = rng.sample(range(d), 2)
            block[p] ^= block[q]
        cols += block
    return d, cols


def extract(d, cols):
    mask = (1 << d) - 1
    rel = split((col, 1 << i) for i, col in enumerate(cols))[1]
    shared, sections = [], {}
    for i in (0, 3, 4):
        Ki = split(((v >> (i*d)) & mask, v) for v in rel)[1]
        sections[i], intersection = split(((v >> (2*d)) & mask, v) for v in Ki)
        shared += intersection
        Zi = [v for v, _ in sections[i].values()]
        Z = Zi if i == 0 else split([(z, z) for z in Z] + [(z, 0) for z in Zi])[1]
    J = split((v, 0) for v in shared)[0]
    equations = list(J.values())
    for i, shift in [(0, 0), (3, d)]:
        equations.extend((lift(z, sections[i]) ^ lift(z, sections[4]), z << shift)
                         for z in Z)
    graph = [(v & mask, v >> d) for v in split(equations)[1]]
    domain, deps = split((z, y) for z, y in graph)
    assert not deps
    # S here is the recovered slot operator restricted to the graph domain.
    S, deps = split((y ^ z, y) for z, y in graph)
    assert not deps
    for v, _ in S.values():
        lift(v, domain)
    f, g = [], []
    for v, w in S.values():
        w2 = lift(w, S)
        w3 = lift(w2, S)
        f.append((w3 ^ w ^ v, v))
        g.append((w3 ^ w2 ^ v, v))
    return len(J), len(Z), len(graph), len(split(f)[1]), len(split(g)[1])


if __name__ == "__main__":
    rng = Random(9211)
    for a, b in [(1, 0), (0, 1), (2, 1), (1, 2)]:
        for j, pad in [(0, 0), (2, 1)]:
            observed = extract(*square(j, a, b, pad, rng))
            r = 3*(a+b)
            assert observed == (2*(2*j+r+pad)**2, r*r, 3*(a*a+b*b), 3*a*a, 3*b*b)
            print((a, b, j, pad), observed)
