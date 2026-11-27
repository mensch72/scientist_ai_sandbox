import Tier0.Demo

/-!
# Demo for the trainer symmetrised over all of `C₂`

Not part of the default build: the initial distribution has `24⁴ = 331 776` points and this file
takes about two minutes to evaluate.  Run it with `lake build Tier0.DemoFullGroup`.

Expected output: `331776`, then the law of `Q₀(W = T₁ | p = 1)`, which is symmetric about `½`:

```
[(14/25, 1/216), (23/50, 1/216), (107/200, 1/27), (97/200, 1/27), (51/100, 1/12), (3/5, 1/108),
 (23/40, 2/27), (21/40, 2/27), (11/20, 1/6), (1/2, 1/54), (2/5, 1/108), (19/40, 2/27),
 (17/40, 2/27), (9/20, 1/6), (27/50, 1/216), (11/25, 1/216), (103/200, 1/27), (93/200, 1/27),
 (49/100, 1/12)]
```
-/

namespace Tier0.Demo

open Tier0.Two

#eval HC₂.length
#eval (theoryLaw (trainer₂C 𝔔₂ (1 / 4) (FinDist.pure w₂)) 0).histogram

/-! The expected distance of two coupled runs (`Tier0/CoupledSGD.lean`) after two steps; about
twenty seconds.  Output: `(2, 2673 / 32768)`. -/
#eval (2, coupledDist 2)

end Tier0.Demo
