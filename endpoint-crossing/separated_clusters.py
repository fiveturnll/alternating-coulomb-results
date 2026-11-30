"""Exact constants for isolated short bonds, with arbitrarily many monomers or dimers."""
from rational import Q, powers


def run():
    low, high = Q(11, 4), Q(14, 5)
    separation, cutoff = Q(16), Q(111, 100)
    # Lower bound for repulsion / Coulomb attraction between two short dimers.
    factor = 2 * (1 - (cutoff / (separation + cutoff))**2) / (high * cutoff**2)
    assert factor**5 * (separation + cutoff) > 1
    # Excess internal binding pays for both exterior half-lines.
    remaining = (powers(cutoff, -low)[0] - 1) / low + 1 - 1/cutoff
    remaining -= 2*cutoff / (separation * (separation + cutoff))
    assert remaining > Q(1, 4000)
    # Compare derivatives on [cutoff,2] and [2,16] respectively.
    assert 1 - 1 / cutoff > 2 * (Q(2) / (separation + 2))**2
    assert 1 - Q(1,2) >= 2 * (separation / (2*separation))**2
    # Three half-line charges of 1/G can be assigned to each singleton.
    assert (1-1/low)/2 > 3/separation
    print('Isolated short bonds, G=16 and L=1.11: all scalar tests pass on 11/4 <= p <= 14/5.')
    print('Covers arbitrary finite open chains and all even periods, when every two consecutive gaps contain one >= 16 d_p.')


if __name__ == '__main__':
    run()
