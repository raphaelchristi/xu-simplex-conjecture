"""Exact finite certificates for the simplified proof of Xu Conjecture 4.4.
Python 3 standard library only. The all-dimensional analytical argument is
in paper/manuscript.pdf; the finite checks alone are not a proof of the conjecture.
"""
from fractions import Fraction as F
from math import comb, factorial


def R(d):
    assert d >= 1
    return d * sum(comb(d, q) * q ** (d - 1) for q in range(d + 1))


def small_certificate(r):
    N = 4 if r == 3 else max(2, r)
    a = [F(0) for _ in range(N + 1)]
    a[0], a[1], a[2] = F(-1), F(6), F(-4)
    for j in range(1, r + 1):
        a[j] += F((-1) ** j * R(j) * comb(r, j), r ** j)
    beta = [sum((a[j] * F(comb(i, j), comb(N, j))
                 for j in range(i + 1)), F(0))
            for i in range(N + 1)]
    assert all(-1 <= v <= 1 for v in beta)
    # Independently expand the Bernstein representation back into powers.
    reconstructed = [sum((beta[i] * comb(N, i) * comb(N-i, j-i)
                          * (-1)**(j-i) for i in range(j+1)), F(0))
                     for j in range(N+1)]
    assert reconstructed == a
    return N, min(beta), max(beta)


def large_certificate():
    odds = (1, 3, 5, 7, 9)
    L = {q: F((4*q)**q, 11**q * factorial(q)) for q in odds}
    C = sum(L.values())
    K = sum(L[q] * (F(3*q,4) + F(q*q,2*(12-q))) for q in odds)
    assert C == F(148798512092, 148550704533) > 1
    assert K == F(20792819856839, 3713767613325) < 6
    # e <= sum_{k=0}^3 1/k! + 5/96 = 87/32 < 11/4;
    # (11/4)^2 < 8 gives exp(2/3) < 2.
    assert sum((F(1, factorial(k)) for k in range(4)), F(0)) + F(5,96) == F(87,32) < F(11,4)
    assert F(11,4)**2 < 8
    return L, C, K


if __name__ == '__main__':
    print('Finite Bernstein certificates: r degree min max')
    for r in range(1, 12):
        print(r, *small_certificate(r))
    L, C, K = large_certificate()
    print('L:', L)
    print('C =', C, '> 1')
    print('K =', K, '< 6')
    print('All finite proof certificates passed using exact rational arithmetic.')
