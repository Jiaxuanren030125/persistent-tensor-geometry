"""Exact checks for the tensor signs, matrix supports, and sharp word obstruction."""
from functools import cache
from itertools import combinations, product
from math import comb


def sign(n):
    return -1 if n % 2 else 1


def tensor_checks():
    # Bits suffice for signs. Source height u, middle v, output r.
    # Outer word degree p, inner word degree q, outer weight n.
    for u, v, r, p, q, n in product(range(2), repeat=6):
        encode = sign(p*v)
        # Internal differential and the source horizontal face.
        assert encode*sign(r) == sign(r-v)*sign((p-1)*v)
        if v == 0:
            assert encode*sign(r-v+p+1) == sign(r-v+1)*sign(p*(v+1))
        # Compare raw translated composition with the tensor multiplication.
        raw = sign(p*v)*sign(q*u)*sign(n*(v-u+q))
        tensor = sign(p*(v-u))*sign(n*(v-u+q))*sign((p+q)*u)
        assert raw == tensor
        # Supercommutator with D on the first factor.
        assert sign(p-n)*sign(n) == sign(p)
        # Leibniz rule on the translated product.
        assert sign(n*q+p) == sign(p-n+n*(q-1))


def action(w, c, odd=0):
    """Signed scalar on one basis vector at z = w_variable = 1."""
    i = c ^ odd
    color = c
    for letter in reversed(w):
        if letter == "a":
            color ^= 1
        elif i == color:
            return 0
        else:
            i ^= 1
    return sign((color-c)*(c ^ odd))


def word_checks(d):
    count = even = odd = 0
    for n in range(1, 2*d+4):
        h = n-1
        for a in range(n % 2, (3*d-1)*n//d - 2*h + 1, 2):
            for slots in combinations(range(a+h), h):
                w = "".join("h" if j in slots else "a" for j in range(a+h))
                for c in range(2):
                    count += 2
                    if action(w, c, 0):
                        even += 1
                        assert a == n and n <= 2*d
                    if action(w, c, 1):
                        odd += 1
                        assert a in (n-2, n)
    return count, even, odd


def trace_checks():
    # Coefficients of F - 2F^2 + F^3 = y with F(0) = 0.
    coeff = [0, 1]
    for m in range(2, 65):
        sq = sum(coeff[j]*coeff[m-j] for j in range(1, m))
        cube = sum(coeff[j]*coeff[k]*coeff[m-j-k]
                   for j in range(1, m) for k in range(1, m-j))
        coeff.append(2*sq-cube)
        assert coeff[m] > 0 and m*coeff[m] == comb(3*m-2, m-1)
    return coeff[1:7]


def add(dst, src, coefficient):
    for w, x in src.items():
        dst[w] = dst.get(w, 0) + coefficient*x
        if not dst[w]:
            del dst[w]


def u_times(p):
    return {u+w: v*x for u, x in [("ha", 1), ("ah", -1)] for w, v in p.items()}


@cache
def primitive(w):
    if w.startswith("aa"):
        p = primitive(w[2:]).copy()
        add(p, {"h"+w[2:]: -1}, 1)
        return p
    if w.startswith("ah"):
        return u_times(primitive(w[2:]))
    return {}


def build(d):
    # Solve T(1+T)^2 = y and U = 1/(1+T) through y^d.
    T, U = [0], [1]
    for m in range(1, d+1):
        sq = sum(T[j]*T[m-j] for j in range(1, m))
        cube = sum(T[j]*T[k]*T[m-j-k] for j in range(1, m) for k in range(1, m-j))
        T.append(int(m == 1) - 2*sq - cube)
        U.append(-sum(T[j]*U[m-j] for j in range(1, m+1)))
    K, cycle, residual = {}, {"a": 1}, []
    for n in range(1, 2*d+4):
        for c in (0, 1):
            rhs = {"": 1} if n == 2 else {}
            for j in range(1, n):
                i = n-j
                for s, a in K[i, (c+j) % 2].items():
                    for t, b in K[j, c].items():
                        add(rhs, {s+t: a*b}, -sign(i*(j-1)))
            ans = {}
            for w, x in rhs.items():
                add(ans, primitive(w), x)
            k = 0
            if n <= 2*d:
                m = n//2
                if n % 2:
                    k = int(m == 0) if c else -U[m]
                else:
                    a = U[d] if m == d else 0
                    k = T[m]-a if c else a
                current = sum(action(w, c)*x for w, x in ans.items())
                step = sum(action(w, c)*x for w, x in cycle.items())
                assert abs(step) == 1
                add(ans, cycle, step*(k-current))
            assert sum(action(w, c)*x for w, x in ans.items()) == k
            # Recompute dK_n directly on the actual colored words.
            diff = {}
            for w, x in ans.items():
                assert w.count("h") == n-1 and w.count("a") % 2 == n % 2
                assert (len(w)+n-1)*d <= (3*d-1)*n
                for r, letter in enumerate(w):
                    if letter == "h":
                        left, right = w[:r], w[r+1:]
                        add(diff, {left+right: 1, left+"aa"+right: -1}, x*sign(left.count("h")))
            add(diff, rhs, -1)
            if n < 2*d+3:
                assert not diff
                K[n, c] = ans
            else:
                error = sum(action(w, c, 1)*x for w, x in diff.items())
                assert error == sign(c+d+1)*comb(3*d+1, d)//(d+1)
                residual.append(error)
        cycle = u_times(cycle)
    return residual


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tensor_checks()
    for d in range(2, 5):
        print("d, total actions, surviving P, surviving Q", d, *word_checks(d))
        print("Solved through", 2*d+2, "next signed residuals", build(d))
    print("First six trace magnitudes", trace_checks())
