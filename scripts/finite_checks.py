#!/usr/bin/env python3
"""Exact finite-volume convention checks. These values are never inputs to Lean."""

from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, isqrt, prod


def require(p, why):
    if not p:
        raise ArithmeticError(why)


def compositions(n, sites):
    return comb(n + sites - 1, sites - 1)


def rising(v, k):
    return prod(range(v, v + k))


def static_cycle_check(n, v, z):
    # At inverse temperature zero, each cycle of a seam has v possible locations.
    # Partition all permutations by the length of the cycle of particle 0.
    classes = [
        comb(n - 1, k - 1) * factorial(k - 1) * v * rising(v, n - k)
        for k in range(1, n + 1)
    ]
    require(sum(classes) == z * factorial(n), "seam normalization")
    pairs = Fraction(sum(i * x for i, x in enumerate(classes)), (n - 1) * sum(classes))
    tag = Fraction(sum((i + 1) * x for i, x in enumerate(classes)), sum(classes))
    # Given the occupations, two particles at one site have probability 1/2
    # to be on the same cycle in the uniform seam permutation at that site.
    occ = sum(k * (k - 1) * compositions(n - k, v - 1) for k in range(2, n + 1))
    require(pairs == Fraction(v * occ, 2 * n * (n - 1) * z) == Fraction(1, v + 1),
            "ordered distinct particles")
    require(tag == 1 + (n - 1) * pairs, "tag identity")
    print("zero time", "Z", z, "P2", pairs, "mean tag length", tag)


def occupation_trace(n, v, size, edges):
    # All occupations on the active axis line, spectator sites summed by stars and bars.
    # The two calculations accumulate normalized boson weights and labelled choices.
    total = 0
    for occ in product(range(n + 1), repeat=size):
        left = n - sum(occ)
        if left < 0:
            continue
        row = list(occ)
        squared = 1
        choices = 1
        for a, b in edges:
            if row[a] == 0:
                break
            choices *= row[a]
            squared *= row[a] * (row[b] + 1)
            row[a] -= 1
            row[b] += 1
        else:
            require(tuple(row) == occ, "path closure")
            root = isqrt(squared)
            require(root * root == squared and root == choices, "square-root convention")
            total += root * compositions(left, v - size)
    return total


def winding_check(n, v, z):
    side = 3
    one = occupation_trace(n, v, 2, [(0, 1), (1, 0)])
    require(one == comb(n + v, v + 1), "nearest-neighbor insertion")
    print("nearest G, coefficient of B*r", Fraction(one, z))
    # On a torus of side 3, winding in three hops forces a directed triangle
    # along one coordinate line. Count one axis only.
    both = 0
    for sign in (-1, 1):
        edges = [(i, (i + sign) % side) for i in range(side)]
        crossing = sum(int((a, b) == (2, 0)) - int((a, b) == (0, 2)) for a, b in edges)
        require(crossing == sign and side * crossing == len(edges) * sign, "winding unit")
        traces = []
        for path in permutations(edges):
            tr = occupation_trace(n, v, side, path)
            # Each site contributes n_x or n_x+1 according to its two time stamps.
            k = sum(path.index((i, (i + sign) % side)) <
                    path.index(((i - sign) % side, i)) for i in range(side))
            require(tr == comb(n - k + v + 2, v + 2), "generating function")
            traces.append(tr)
        both += (v // side) * sum(traces) * crossing**2
    w = Fraction(both, factorial(side) * z)
    expected = Fraction(v // side, z) * (comb(n + v + 1, v + 2) + comb(n + v, v + 2))
    require(w == expected, "time order and orientations")
    print("one axis W2, coefficient of (B*r)^3", w)
    print("stiffness/U, coefficient of B^2*r^3", Fraction(side**2, v) * w)


def exit_check():
    # Repeated traversal uses the same permutation. The exit sets here are distinct.
    states = [(0, 1), (1, 0)]
    marginals = [Fraction(sum(p[i] == i for p in states), len(states)) for i in range(2)]
    joint = Fraction(sum(p == (0, 1) for p in states), len(states))
    require(joint**4 <= prod(marginals) < joint, "separate exits")
    print("two distinct exit sets", "joint", joint, "fourth power", joint**4,
          "product", prod(marginals))


if __name__ == "__main__":
    print("3D torus L=3 N=V=27 U=1, exact integers and rational numbers")
    normalizer = compositions(27, 27)
    static_cycle_check(27, 27, normalizer)
    winding_check(27, 27, normalizer)
    exit_check()
