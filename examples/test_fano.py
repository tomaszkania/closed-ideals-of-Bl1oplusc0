"""Independent checks for the finite example in the manuscript."""

from itertools import product
from unittest import TestCase

from fano import H, Matrix, delta, pairing


def direct_norm(matrix: Matrix) -> int:
    """Evaluate the bilinear norm by enumerating both sign vectors.

    Parameters
    ----------
    matrix : Matrix
        Non-empty matrix with integer entries.

    Returns
    -------
    int
        The real norm from ell-infinity to ell-one.
    """
    entries = [(i, j, x) for i, row in enumerate(matrix)
               for j, x in enumerate(row) if x]
    return max(
        abs(sum(x * u[i] * v[j] for i, j, x in entries))
        for u in product((-1, 1), repeat=len(matrix))
        for v in product((-1, 1), repeat=len(matrix[0]))
    )


class FanoTests(TestCase):
    """Check the norms and the rôle of repetitions in Lemma 2.2."""

    def test_signed_and_unsigned(self) -> None:
        """Check each stated norm against all pairs of signs."""
        unsigned = tuple(tuple(abs(x) for x in row) for row in H)
        for matrix, expected in ((H, 15), (unsigned, 21)):
            self.assertEqual(direct_norm(matrix), expected)
            self.assertEqual(delta(matrix), expected)

    def test_repeated_indices(self) -> None:
        """Check both oriented parts and their sum using explicit index maps."""
        index = (0, 1, 0, 1, 0, 1, 0)
        for matrix, expected in (
            (((1, 1), (0, 1)), 14),
            (((0, 0), (0, 1)), 4),
            (((1, 1), (0, 0)), 10),
        ):
            expanded = tuple(
                tuple(H[i][j] * matrix[r][s] for j, s in enumerate(index))
                for i, r in enumerate(index)
            )
            self.assertEqual(direct_norm(expanded), expected)
            self.assertEqual(pairing(matrix), expected)
