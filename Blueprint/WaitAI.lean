/-
Copyright (c) 2026 Luna Luteus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna Luteus
-/
import PandocVerso
import Ninegates.Wait

blueprint_attach "def-full-sided-wait" (lean := [Ninegates.FullSidedWait, Ninegates.LiveFullSidedWait])
blueprint_attach "def-draw-pair-relation" (lean := Ninegates.DrawPair)
