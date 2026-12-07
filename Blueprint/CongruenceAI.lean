/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.Congruence

blueprint_attach "prp-draw-pair-congruence" (lean := Ninegates.DrawPair.rankSum_mod)
blueprint_attach "def-fixed-interchanging-classes" (lean := [Ninegates.Hand.fixedClass, Ninegates.Hand.partnerClass])
blueprint_attach "prp-class-size-congruence" (lean := Ninegates.Hand.classSize_modEq)
