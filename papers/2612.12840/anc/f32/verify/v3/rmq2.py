import numpy as np

class RMQ2:

    def __init__(self, A):
        A = np.asarray(A, np.float64)
        self.shape = A.shape
        self.mn = {}
        self.mx = {}
        nx, ny = A.shape
        kx = 0
        base_mn, base_mx = (A, A)
        while 1 << kx <= nx:
            ky = 0
            mn, mx = (base_mn, base_mx)
            while 1 << ky <= ny:
                self.mn[kx, ky] = mn
                self.mx[kx, ky] = mx
                h = 1 << ky
                if 1 << ky + 1 > ny:
                    break
                mn = np.minimum(mn[:, :-h], mn[:, h:])
                mx = np.maximum(mx[:, :-h], mx[:, h:])
                ky += 1
            h = 1 << kx
            if 1 << kx + 1 > nx:
                break
            base_mn = np.minimum(base_mn[:-h, :], base_mn[h:, :])
            base_mx = np.maximum(base_mx[:-h, :], base_mx[h:, :])
            kx += 1

    @staticmethod
    def _lg(n):
        return np.floor(np.log2(np.maximum(n, 1))).astype(int)

    def query(self, i0, i1, j0, j1):
        i0, i1, j0, j1 = [np.asarray(v, int) for v in (i0, i1, j0, j1)]
        kx = self._lg(i1 - i0 + 1)
        ky = self._lg(j1 - j0 + 1)
        mn = np.full(i0.shape, np.inf)
        mx = np.full(i0.shape, -np.inf)
        for a in np.unique(kx):
            for b in np.unique(ky):
                m = (kx == a) & (ky == b)
                if not m.any():
                    continue
                Mn, Mx = (self.mn[a, b], self.mx[a, b])
                ia_, ib_ = (i0[m], i1[m] - (1 << a) + 1)
                ja_, jb_ = (j0[m], j1[m] - (1 << b) + 1)
                mn[m] = np.minimum(np.minimum(Mn[ia_, ja_], Mn[ia_, jb_]), np.minimum(Mn[ib_, ja_], Mn[ib_, jb_]))
                mx[m] = np.maximum(np.maximum(Mx[ia_, ja_], Mx[ia_, jb_]), np.maximum(Mx[ib_, ja_], Mx[ib_, jb_]))
        return (mn, mx)
