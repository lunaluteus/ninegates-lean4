/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import VersoManual
import VersoBlueprint
import PandocVerso
import Ninegates.Classification.Examples

blueprint_attach "lem-standard-mahjong-minimal-counts"
  (lean := [Ninegates.not_minimalFullSidedWait_of_le, Ninegates.isEmpty_minimalFullSidedWait_of_le,
    Ninegates.FullSidedWait.minimal_n_plus_one, Ninegates.card_minimalFullSidedWait_n_plus_one,
    Ninegates.card_minimalFullSidedWait_order_one])

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Minimal waits in standard Mahjong (AI)" =>

The following lemma formalizes {ref "exm-standard-mahjong" (domain := pandocAnchor)}[Example 39].

:::lemma_ "lem-standard-mahjong-minimal-counts"
For $`n\ge 1`, there are no minimal full-sided $`(n,m)`-waits when $`m\le n`.
All full-sided $`(n,n+1)`-waits are minimal. There are six such waits for
$`n=1` and eight for every $`n\ge 2`.
:::

:::proof "lem-standard-mahjong-minimal-counts"
{bpref "prp-no-m-le-n-full-wait"}[Nonexistence below the standard count]
rules out a full-sided wait with at most $`n` melds. Removing a nonzero
meldable hand from a wait with $`n+1` melds decreases its meld count, so
every wait at that count is minimal. The counts follow from
{bpref "thm-main"}[the classification].
:::
