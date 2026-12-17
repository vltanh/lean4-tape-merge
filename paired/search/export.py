"""Serialize the three proposed certificates from the optional search."""
import numpy as np

pairs = [58, 47, 35, 56, 45, 33, 23, 54, 44, 43, 32, 42, 57, 46, 34, 31, 22, 53, 24, 11, 12, 21]
labels = [(bit, v // 10, v % 10) for v in [0] + pairs for bit in range(2)]
g = np.fromfile("t1c.bin", np.int8).reshape(85, 156, 48, 48)[:56, :136, :46, :46].copy()
p = np.fromfile("period.bin", np.int32).reshape(48, 48, 32, 11)
rows = []
for a, r, s in labels:
    d = x = y = c = 0
    if r:
        d, _, x, y, c = min(
            (int(g[x, y, a, c])-c, y-c-x, x, y, c)
            for x in range(r) for y in range(s, 12) for c in (0, 1)
            if not (c and (not x or y == s)) and -2 <= y-c-x <= 7
        )
    rows.append((a, r, s, d, x, y, c))
with open("table.txt", "w") as out:
    for row in rows:
        print(*row, file=out)
    for i, left in enumerate(rows):
        for j, right in enumerate(rows):
            for d in range(left[3]+right[3], 5):
                print(*p[i, j, :8, d+2], file=out)

local = np.fromfile("more.bin", np.int16).reshape(52, 86, 2, 2, 1081)
g[:51, :85, :2, :2] = np.minimum(g[:51, :85, :2, :2], local[:51, :85, :, :, 0])
g[0, 0] = 90
g.tofile("base.dat")
q = np.full((28, 53, 2, 2, 987), 90, np.int8)
for m in range(28):
    for n in range(53):
        if m+n == 0:
            continue
        q[m,n,:,:,0] = np.minimum(local[m,n,:,:,0], 90)
        for i in range(min(17,m)):
            k = min(29,n)*2
            q[m,n,:,:,1+58*i:1+58*i+k] = np.minimum(local[m,n,:,:,1+60*i:1+60*i+k], 90)
q.tofile("small.dat")
