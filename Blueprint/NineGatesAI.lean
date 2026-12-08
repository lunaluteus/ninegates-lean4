/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import VersoManual
import VersoBlueprint
import PandocVerso
import Ninegates.Classification.NineGates

blueprint_attach "lem-nine-gates-draw-pair"
  (lean := [Ninegates.fixedClass_nineGatesHand, Ninegates.drawPair_nineGatesHand_iff])

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Draw-pair relation of Nine Gates (AI)" =>

:::lemma_ "lem-nine-gates-draw-pair"
For every positive order $`n`, the Nine Gates hand has fixed class $`2`. Its
{bpref "def-draw-pair-relation"}[draw-pair relation] consists of draws of class
$`0` pairing at rank $`1`, draws of class $`1` pairing at rank $`3n`, and
draws of class $`2` pairing at their own rank, as in
{ref "exm-draw-pair-nine-gates" (domain := pandocAnchor)}[Example 18].
:::

:::proof "lem-nine-gates-draw-pair"
The interval of all ranks is sequentially meldable, so its rank sum vanishes
modulo three. The additional endpoint pairs give the rank sum of Nine Gates
residue two. The draw-pair congruence fixes the pair's residue. At a distinct
rank, only the two endpoints have enough copies for a pair, so every draw can
have at most the stated pair. Full-sidedness supplies a pair for every draw.
:::
