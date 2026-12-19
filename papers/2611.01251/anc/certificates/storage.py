"""Lossless bounded-support storage for the two integer endpoint arrays."""
import zlib
import numpy as np


class IntervalStore(dict):
    """Store the nonzero support of each pair and decompress on demand."""

    def __setitem__(self, key, pair):
        lower, upper = pair
        used = np.flatnonzero((lower != 0) | (upper != 0))
        if used.size:
            left, right = int(used[0]), int(used[-1]) + 1
            data = tuple(zlib.compress(a[left:right].tobytes(), 1) for a in pair)
        else:
            left = right = 0
            data = (b'', b'')
        super().__setitem__(key, (len(lower), left, right, data))

    @staticmethod
    def unpack(item):
        size, left, right, data = item
        arrays = (np.zeros(size, dtype=np.int64), np.zeros(size, dtype=np.int64))
        if right > left:
            for arr, block in zip(arrays, data):
                arr[left:right] = np.frombuffer(zlib.decompress(block), dtype=np.int64)
        return arrays

    def __getitem__(self, key):
        return self.unpack(super().__getitem__(key))

    def pop(self, key, *default):
        item = super().pop(key, *default)
        return self.unpack(item) if item is not None else None
