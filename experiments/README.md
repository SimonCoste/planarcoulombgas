# Four realizations of a 64-point Coulomb gas

Sixty-four points in the disk of area 64, sampled from the planar Coulomb gas at inverse temperature \(\beta = 2\). The density is

\[
p(X) \propto \prod_{i<j}|x_i-x_j|^\beta \exp\Bigl(-\frac{\pi\beta}{2}\sum_i|x_i|^2\Bigr),
\]

and it vanishes outside the disk. Each panel is an independent reflected Langevin chain.

```bash
uv run --no-project --with numpy --with matplotlib python experiments/coulomb.py
```

The same run writes `out/realizations.npz` with the four configurations.

[index.html](index.html) is a small page for a 128-point gas. Open it in a browser, generate a cloud, and move the temperature: the same points keep moving under the new noise and settle again. From this folder:

```bash
python3 -m http.server 8765
```

![Four realizations](out/realizations.png)
