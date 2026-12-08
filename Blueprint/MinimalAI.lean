/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import VersoManual
import VersoBlueprint
import PandocVerso
import Ninegates.Minimal

blueprint_attach "def-minimal-full-sided-wait" (lean := Ninegates.MinimalFullSidedWait)
blueprint_attach "lem-minimal-doubled-ranks"
  (lean := [Ninegates.fullSidedWait_doubledRanksWait,
    Ninegates.minimalFullSidedWait_doubledRanksWait])
blueprint_attach "prp-M-m-one" (lean := Ninegates.minimalFullSidedWait_order_one_iff)
blueprint_attach "prp-M-m-bounds" (lean := Ninegates.exists_maximal_minimal_meldCount)

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "The lower bound for minimal waits (AI)" =>

The following construction gives the lower bound in {bpref "prp-M-m-bounds"}[the meld-count bounds].

:::lemma_ "lem-minimal-doubled-ranks"
For every positive order $`n`, the hand $`(3,2^{3n-1})` is a minimal
full-sided $`(n,2n)`-wait.
:::

:::proof "lem-minimal-doubled-ranks"
On a draw $`i\equiv1\pmod3`, use a pair at rank one. The rest consists of
one tile at each rank, plus one tile at each rank of the two intervals
$`[2,i]` and $`[i,3n]`. All three intervals have length divisible by three.

On another draw $`i`, group the ranks into blocks of three starting at rank
one. Use the other interchanging rank of the block containing $`i` as the
pair. Use triplets at ranks one and $`i`. If the chosen block starts at
$`3a+1`, the rest consists of two copies of each of the intervals
$`[2,3a+1]` and $`[3a+4,3n]`, each of length divisible by three.

It suffices to rule out removing a single meld, since adding melds preserves
full-sidedness. After removing the only available triplet, at rank one, draw
rank one. The remainder after taking a winning pair would have a deficit of
three tiles in the fixed class and at most two tiles at each rank. It would
therefore have to be sequentially meldable and have equal class sizes, a
contradiction.

After removing a sequence, draw at one of its interchanging ranks. The
remainder after taking a winning pair would have three more tiles in the draw
class than in the pair class, so it would need a triplet in the draw class.
The removed sequence leaves every rank of that class with at most two tiles
after the draw, again a contradiction.
:::
