"""Check the real matrix estimates on a signed Fano incidence matrix.

Run with Python 3.9 or later. This finite example illustrates the splitting
argument only. It does not satisfy the small-norm requirement for the blocks
in the infinite construction.
"""

from itertools import combinations, product

Matrix = tuple[tuple[int, ...], ...]

# On Z/7Z, row i represents the line {i, i+1, i+3}.
SIGNS = {0: 1, 1: 1, 3: -1}
H: Matrix = tuple(
    tuple(SIGNS.get((j - i) % 7, 0) for j in range(7)) for i in range(7)
)


def delta(matrix: Matrix) -> int:
    """Compute the exact real norm from ell-infinity to ell-one.

    Parameters
    ----------
    matrix : Matrix
        Non-empty rectangular matrix with integer entries.

    Returns
    -------
    int
        Maximum of |u^T matrix v| over real sign vectors u and v.
        For each v, choosing the signs of the row sums optimises u.
    """
    return max(
        sum(abs(sum(a * b for a, b in zip(row, v))) for row in matrix)
        for v in product((-1, 1), repeat=len(matrix[0]))
    )


def pairing(matrix: Matrix) -> int:
    """Maximise the absolute pairing after repeating rows and columns.

    Parameters
    ----------
    matrix : Matrix
        A two-by-two matrix W.

    Returns
    -------
    int
        Maximum absolute sum of h_ij alpha_i beta_j w_(i mod 2, j mod 2)
        over all real sign vectors alpha and beta.
    """
    weighted = tuple(
        tuple(h * matrix[i % 2][j % 2] for j, h in enumerate(row))
        for i, row in enumerate(H)
    )
    return delta(weighted)


def main() -> None:
    """Verify the girth, the norm and the two terms in the pairing estimate."""
    lines = [{j for j, h in enumerate(row) if h} for row in H]
    edges = sum(map(len, lines))
    norm = delta(H)
    assert edges == 21 and norm == 15
    assert delta(tuple(tuple(map(abs, row)) for row in H)) == edges

    # No two lines share two points, so no four-cycle is possible.
    # The following edges give R0-C1-R1-C2-R2-C3-R0.
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    cycle = ((0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (0, 3))
    assert all(H[i][j] for i, j in cycle)
    print(f"Fano graph: {edges} edges, girth {len(cycle)}, real norm {norm}")

    # Root the path C0-R0-C1-R1 at R0. Only R1 has an outgoing row
    # edge (L). Both columns point to R0 (K). Split before repeating:
    # in the repeated matrix rows 0, 2 and columns 0, 2 form a four-cycle.
    W = tuple(row[:2] for row in H[:2])
    L = ((0, 0), (0, 1))
    K = ((1, 1), (0, 0))
    assert all(W[i][j] == L[i][j] + K[i][j] for i, j in product(range(2), repeat=2))
    assert max(sum(map(abs, row)) for row in L) == 1
    assert max(sum(map(abs, col)) for col in zip(*K)) == 1

    total, left, right = map(pairing, (W, L, K))
    assert (total, left, right) == (14, 4, 10)
    assert total <= left + right and max(left, right) <= norm
    print(f"Repeated pairing: {total} <= {left} + {right} <= 2 x {norm}")


if __name__ == "__main__":
    main()
