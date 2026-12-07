import VersoBlueprint
import PandocVerso.Markup

open Verso.Genre Verso.Genre.Manual Informal PandocVerso

#doc (Manual) "Beyond Nine Gates: Classification of Full-Sided Mahjong Waits with 3n Ranks" =>

*Abstract.* Mahjong is a traditional tile-based game popular in East and Southeast Asia. Combinatorial study of Mahjong hands has been a topic of interest in recreational mathematics, with the Nine Gates hand being a well-known example. This single-suit Mahjong hand $`\{1,1,1,2,3,4,5,6,7,8,9,9,9\}` consists of $`13` tiles of a single suit ranked $`1` through $`9`, arranged such that drawing any tile from that suit completes a winning hand of a pair and $`4` melds, regardless of the tile’s rank. Folklore has circulated that Nine Gates is the unique single-suit hand with this $`9`-sided-wait property. While prior works have verified this uniqueness by exhaustive computer enumeration across different finite configurations, we present a general classification of full-sided waits for Mahjong variants with $`3n` ranks and $`n+1` melds. For every $`n\geq2`, we report exactly $`8` full-sided waits, of which Nine Gates is the unique live one that respects the $`4`-copy bound. Notably, our proof requires no exhaustive enumeration or any prior knowledge of the classification result. To address the problem in its right generality, a comprehensive combinatorial framework is developed, allowing the number of ranks, the number of melds, and the upper bound on tile multiplicities to vary independently. The reliability of our results is partially supported by a manually curated ongoing formalization in Lean 4. 

# Introduction
%%%
tag := "introduction"
%%%

_Mahjong_ is a traditional tile game popular in China, Japan, and other parts of East and Southeast Asia. The game is played with a deck of tiles ranked $`1` through $`9` in three suits, with $`4` copies of each tile. A winning hand consists of one pair and $`4` melds, each meld being either three identical tiles (a triplet) or three tiles of consecutive ranks (a sequence). Four players take turns drawing and discarding tiles, with the goal of completing a winning hand.

Combinatorial study of Mahjong hands has been a topic of interest in recreational mathematics, with the _Nine Gates_ hand being a well-known example. This single-suit Mahjong hand $$`\{1,1,1,2,3,4,5,6,7,8,9,9,9\}` consists of $`13` tiles of a single suit arranged such that drawing any tile from that suit completes a winning hand, regardless of the tile’s rank. Such a hand is known as a _nine-sided wait_. Completing Nine Gates earns an award in the highest scoring category across many Mahjong variants (see e.g. (Association 2025)), earning it fame among Mahjong players.

Despite its celebrity, the uniqueness of Nine Gates, in the sense that it is the only $`13`-tile single-suit hand that wins after drawing any rank while respecting the $`4`-copy bound, has largely circulated as folklore. Existing mathematical and computational studies of Mahjong hands have largely focused either on algorithmic aspects such as computing the _deficiency number_ (the minimum number of tile replacements needed to complete a winning hand) and optimal discard policies (Li and Yan 2019; Wang et al. 2022; Yan et al. 2024), or on computer-assisted enumeration in the conventional $`13`-tile game. The preprint (Cheng et al. 2019, Proposition 5.1) verifies the uniqueness of Nine Gates by programmatically enumerating all $`93600` $`13`-tile single-suit hands containing at most $`4` copies of each rank, and (Stephenson 2022) extends this computational approach to classify the wait patterns into $`828` categories. Independently, (耿济 2010) reports $`5` solutions with a weaker formulation: first draw a $`13`-tile hand from the $`36`-tile suit, then ask whether any tile drawn from the remaining $`23` tiles completes a winning hand. His classification is incomplete: a computer search reveals $`9` solutions, including $`8` from Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] and one additional hand $`\{2,3,3,3,3,4,5,6,7,7,7,7,8\}`.

Beyond the classical $`9`-rank, $`13`-tile game, three natural generalizations arise. First, one may generalize the suit to $`3n` ranks while scaling the winning hand proportionally to one pair and $`n+1` melds. We found no prior academic work on this generalized setting, though it has been discussed in online forums. A Zhihu question collects proposed proofs of the uniqueness result for $`3n` ranks and $`n+1` melds, where Goldenrain’s answer (Goldenrain 2026), in particular, presents a promising argument as handwritten notes, reducing the problem to a finite enumeration of small cases. Second, there are other Mahjong variants that alter the number of melds without changing the ranks: most notably, _Taiwanese Mahjong_ is played with $`9`-rank, $`16`-tile hands that require one pair and $`5` melds (instead of $`4`) to win. In this setting, (Cheng et al. 2019, sec. 6) reports $`11` nine-sided waits. Third, most of the works above require the $`9`-sided wait to be _live_, that is, the completed hands must respect the $`4`-copy bound. It’s natural to ask how the result changes if this bound on tile multiplicities is removed.

In this paper, we provide a general combinatorial framework that addresses all three generalizations in a unified manner, and present a classification of full-sided waits in the traditional $`3n`-rank, $`(n+1)`-meld setting. Notably, our proof requires no exhaustive enumeration or any prior knowledge of the classification result. Reliability of our results is partially supported by a manually curated ongoing formalization in Lean 4[^1]. An online visualization tool is also available[^2] for the readers’ convenience.

To state the result in its right generality, we study a generalized single-suit game with $`3n` ranks where a winning hand consists of one pair and $`m` melds; $`(n,m)=(3,4)` recovers the standard $`13`-tile Mahjong configuration, while $`(n,m)=(3,5)` recovers $`16`-tile Taiwanese Mahjong. We call a hand a _full-sided $`(n,m)`-wait_ if drawing any rank completes it to a winning hand, and a full-sided $`(n,m)`-wait is _live_ if all of its completed hands are _valid_, i.e., respect the $`4`-copy upper bound. With this configuration, the natural generalization of Nine Gates, $$`\{1,1,1,2,3,\ldots,3n-1,3n,3n,3n\}` is a live full-sided $`(n,n+1)`-wait. For a more compact presentation, we introduce the multiplicity vector $`(c_1,\ldots,c_{3n})` of a hand $`\boldsymbol c`, where $`c_i` counts the tiles of rank $`i`. The Nine Gates hand is then $`(3,1^{3n-2},3)`, where $`1^{3n-2}` denotes $`3n-2` consecutive entries equal to $`1`. The main result of this paper is the following classification theorem:

:::theorem "thm-main"
*Theorem 1* (Classification of full-sided waits).  

Let $`n` be a positive integer. All full-sided $`(n,n+1)`-waits are precisely the following hands. For $`n=1`, there are $`6` hands, all of which are live: $$`\begin{matrix}
(3,1,3) & (2,3,2) & (3,3,1) & (1,3,3) & (3,2,2) & (2,2,3)
\end{matrix}` For $`n\geq2`, there are $`8` hands $`\mathbf{A}_n,\mathbf{B}_n,\mathbf{B}'_n,\mathbf{C}_n,\mathbf{C}'_n,\mathbf{D}_n,\mathbf{D}'_n,\mathbf{E}_n`. Five are given by $$`\begin{aligned}
\mathbf{A}_n&=(3,1^{3n-2},3) \\
\mathbf{B}_n&=(3,1^{3n-5},4,1,1,0) \\
\mathbf{C}_n&=(1,1,4,1^{3n-5},3,0) \\
\mathbf{D}_n&=(0,1,4,2,1^{3n-6},3,0) \\
\mathbf{E}_n&=(0,1,1,4,1^{3n-8},4,1,1,0) & n\geq3 \\
\mathbf{E}_2&=(0,1,4,4,1,0) & n=2
\end{aligned}` The hands $`\mathbf{B}'_n,\mathbf{C}'_n,\mathbf{D}'_n` are obtained by reversing $`\mathbf{B}_n,\mathbf{C}_n,\mathbf{D}_n`, respectively; $`\mathbf{A}_n` and $`\mathbf{E}_n` are unchanged by reversal. As a direct consequence, $`\mathbf{A}_n` is the unique live full-sided $`(n,n+1)`-wait for $`n\geq2`.
:::

Note that in our formulation, a full-sided wait is not required to be a valid hand. Nevertheless, all full-sided waits listed in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] are valid.

The paper is structured as follows. In Section {span (reference := "sec-formulation") («reference-type» := "ref")}[{ref "sec-formulation"}[2]], we formally model the problem and introduce our notation. In Section {span (reference := "sec-meldability") («reference-type» := "ref")}[{ref "sec-meldability"}[3]], we study meldability, establishing the language and tools for the subsequent analysis. In Section {span (reference := "sec-draw-pair-relation") («reference-type» := "ref")}[{ref "sec-draw-pair-relation"}[4]], we introduce the draw-pair relation to study the structure of full-sided waits. In Section {span (reference := "sec-classification") («reference-type» := "ref")}[{ref "sec-classification"}[5]], we prove a positivity result and classify all full-sided $`(n,m)`-waits for $`m \leq n+1`, proving Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]]. Finally, Section {span (reference := "sec-amt") («reference-type» := "ref")}[{ref "sec-amt"}[6]] discusses minimal full-sided waits and their classification problem as a direction of further research.

# Formulating the Problem
%%%
tag := "sec-formulation"
%%%

In this section, we describe the combinatorial model of generalized single-suit Mahjong hands and formulate the problem of classifying full-sided waits.

Fix an integer $`n\geq1`, called the _order_. We consider a single suit with ranks $`1,2,\ldots,3n`. It is convenient to allow negative multiplicities of ranks, thus we define a hand as follows. A _virtual $`n`-hand_ is an integer vector $`\boldsymbol c=(c_1,\ldots,c_{3n})\in\mathbb Z^{3n}`, where $`c_i` is the _multiplicity_ of rank $`i`. An _$`n`-hand_ is a virtual $`n`-hand with $`\boldsymbol c\in\mathbb N^{3n}`, where $`\mathbb N` is the set of nonnegative integers; it represents a multiset of ranks, with $`\boldsymbol c` as its _multiplicity vector_.

Define a partial order on virtual hands by $`\boldsymbol d\leq\boldsymbol c` if and only if $`d_i\leq c_i` for every rank $`i`. Thus a virtual hand $`\boldsymbol c` is a hand if and only if $`\boldsymbol c\geq\boldsymbol 0`. Properties of virtual hands are automatically inherited by hands. By abuse of language, sometimes we attribute properties of hands to virtual hands. In such cases, the corresponding “being a hand” condition is implicitly required.

_Reversing_ a virtual hand replaces its multiplicity vector by $`(c_{3n},\ldots,c_1)`. Addition and subtraction of virtual hands are always taken coordinatewise in $`\mathbb Z^{3n}`. A hand is _valid_ if $`c_i\leq4` for all $`i`. Unless validity is explicitly required, multiplicities of a hand are unrestricted in $`\mathbb N`.

For a virtual $`n`-hand $`\boldsymbol c\in\mathbb Z^{3n}`, define the $`\mathbb Z`-linear functionals $$`|\boldsymbol c|:=\sum_{i=1}^{3n}c_i
\qquad
S(\boldsymbol c):=\sum_{i=1}^{3n}i c_i
\qquad
|\boldsymbol c|_r:=\sum_{\substack{1\leq i\leq3n\\i\equiv r\pmod3}}c_i` Here $`|\boldsymbol c|` is the _size_ of $`\boldsymbol c` (its total number of tiles when $`\boldsymbol c` is a hand), and $`S(\boldsymbol c)` is its _rank sum_. We call $`|\boldsymbol c|_r` the _size_ of congruence class $`r` in $`\boldsymbol c`: for hands, it counts the tiles whose ranks lie in that class with multiplicity. The following direct fact will be used repeatedly.

:::proposition "prp-class-size-sum-congruence"
*Proposition 2* ().  

For any virtual $`n`-hand $`\boldsymbol c\in\mathbb Z^{3n}`, we have $$`|\boldsymbol c|=|\boldsymbol c|_0+|\boldsymbol c|_1+|\boldsymbol c|_2
\text{ and }
S(\boldsymbol c)\equiv|\boldsymbol c|_1+2|\boldsymbol c|_2\equiv|\boldsymbol c|_1-|\boldsymbol c|_2\pmod3` As a consequence, $`|\boldsymbol c|_0\equiv|\boldsymbol c|_1\equiv|\boldsymbol c|_2\pmod3` if and only if $`|\boldsymbol c|\equiv S(\boldsymbol c)\equiv0\pmod3`.
:::

Let $`\boldsymbol e_i` be the standard basis vector representing a single tile of rank $`i`. A _pair_ is a hand $`2\boldsymbol e_i`. A _meld_ is either a _triplet_ $`\boldsymbol t_i:=3\boldsymbol e_i`, with $`1\leq i\leq3n`, or a _sequence_ $`\boldsymbol s_i:=\boldsymbol e_i+\boldsymbol e_{i+1}+\boldsymbol e_{i+2}`, with $`1\leq i\leq3n-2`. Each triplet $`\boldsymbol t_i` has size $`3`, rank sum $`3i`, and contributes three tiles to a single congruence class; each sequence $`\boldsymbol s_i` has size $`3`, rank sum $`3i+3`, and contributes one tile to each congruence class.

For an integer $`m\geq0`, an _$`(n,m)`-meldable hand_ is an $`n`-hand that is a sum of $`m` melds; it has $`3m` tiles. An $`n`-hand is _meldable_ if it is $`(n,m)`-meldable for some $`m`, including the empty hand when $`m=0`. An _$`(n,m)`-winning hand_ is a sum of one pair and an $`(n,m)`-meldable hand, and consequently has $`3m+2` tiles. The pair in a chosen winning decomposition is called its _winning pair_. Neither the winning pair nor the meld decomposition is required to be unique.

_Drawing_ (a tile of) rank $`i` changes $`\boldsymbol c` to $`\boldsymbol c+\boldsymbol e_i`. For an $`n`-hand $`\boldsymbol c` with $`|\boldsymbol c|=3m+1`, a rank $`i` is an _$`(n,m)`-waiting tile_ of $`\boldsymbol c` if $`\boldsymbol c+\boldsymbol e_i` is an $`(n,m)`-winning hand. It is a _live $`(n,m)`-waiting tile_ if this completed hand is also valid. We call $`\boldsymbol c` an _$`(n,m)`-wait_ if it has at least one waiting tile, and a _live $`(n,m)`-wait_ if it has at least one live waiting tile.

:::definition "def-full-sided-wait"
*Definition 3* ().  

An $`n`-hand $`\boldsymbol c` of size $`3m+1` is a _full-sided $`(n,m)`-wait_ if every rank $`1\leq i\leq3n` is a waiting tile. It is a _live full-sided $`(n,m)`-wait_ if every rank is a live waiting tile.
:::

Equivalently, full-sidedness requires that for every rank $`i` there be a rank $`j` such that $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_j` is $`(n,m)`-meldable. The rank $`j` may depend on $`i` and need not be unique. Note that a full-sided wait is live if and only if $`c_i\leq3` for every $`i`.

One recovers the usual winning condition by taking $`m=n+1`, and the standard Nine Gates construction of live full-sided $`(n,n+1)`-waits is $`\mathbf{A}_n`. The statement of Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] amounts to classifying all full-sided $`(n,n+1)`-waits without assuming validity.

# Meldability
%%%
tag := "sec-meldability"
%%%

## Meld Placements
%%%
tag := "sec-meld-placement"
%%%

By definition, meldability is witnessed by a _meld placement_, which records the numbers of sequences and triplets used in a meld decomposition. We now make this notion precise.

:::definition "def-meld-placement"
*Definition 4* (Meld placement).  

Let $`\boldsymbol c\in\mathbb Z^{3n}` be a virtual $`n`-hand. For any vector $`\sigma=(\sigma_1,\ldots,\sigma_{3n-2})\in\mathbb Z^{3n-2}`, we extend $`\sigma_i` by zero outside $`1\leq i\leq3n-2`.

- A _(virtual) sequence placement_ of $`\boldsymbol c` is a vector $`\sigma=(\sigma_1,\ldots,\sigma_{3n-2})` in $`\mathbb N^{3n-2}` (resp. $`\mathbb Z^{3n-2}`) satisfying $`\boldsymbol c=\sum_{i=1}^{3n-2}\sigma_i\boldsymbol s_i`, or coordinatewise $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}` for every $`1\leq i\leq3n`. We say that $`\boldsymbol c` is _(virtually) sequentially meldable_ if it has a (virtual) sequence placement.
- A _(virtual) triplet placement_ of $`\boldsymbol c` is a vector $`\tau=(\tau_1,\ldots,\tau_{3n})` in $`\mathbb N^{3n}` (resp. $`\mathbb Z^{3n}`) satisfying $`\boldsymbol c=\sum_{i=1}^{3n}\tau_i\boldsymbol t_i`, or coordinatewise $`c_i=3\tau_i`.
- A _(virtual) meld placement_ of $`\boldsymbol c` is a pair $`(\sigma,\tau)` in $`\mathbb N^{3n-2}\times\mathbb N^{3n}` (resp. $`\mathbb Z^{3n-2}\times\mathbb Z^{3n}`) satisfying $`\boldsymbol c=\sum_{i=1}^{3n-2}\sigma_i\boldsymbol s_i+\sum_{i=1}^{3n}\tau_i\boldsymbol t_i`, or coordinatewise $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}+3\tau_i` for every $`1\leq i\leq3n`. We say that $`\boldsymbol c` is _(virtually) meldable_ if it has a (virtual) meld placement.
:::

A meldable hand may have multiple meld placements, e.g. $`3\boldsymbol s_i=\boldsymbol t_i+\boldsymbol t_{i+1}+\boldsymbol t_{i+2}`. By contrast, sequence placements are unique even over $`\mathbb Z`.

:::proposition "prp-virtual-seq-placement"
*Proposition 5* (Characterization of virtual sequence placements).  

For any virtual $`n`-hand $`\boldsymbol c\in\mathbb Z^{3n}` (setting $`c_k=0` for $`k\leq0`), the recurrence $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}` for $`1\leq i\leq3n` with $`\sigma_{-1}=\sigma_0=0` uniquely determines $`\sigma_1,\ldots,\sigma_{3n}\in\mathbb Z`, given in closed form by $$`\sigma_j=(c_j-c_{j-1})+(c_{j-3}-c_{j-4})+\cdots` In particular for the boundary coordinates, $`\sigma_{3n-1}=|\boldsymbol c|_2-|\boldsymbol c|_1` and $`\sigma_{3n}=|\boldsymbol c|_0-|\boldsymbol c|_2`. Consequently:

1. $`\boldsymbol c` is virtually sequentially meldable if and only if $`|\boldsymbol c|_0=|\boldsymbol c|_1=|\boldsymbol c|_2`, in which case its virtual sequence placement $`(\sigma_1,\ldots,\sigma_{3n-2})` is unique.
2. $`\boldsymbol c` is sequentially meldable if and only if $`|\boldsymbol c|_0=|\boldsymbol c|_1=|\boldsymbol c|_2` and $`\sigma_j\geq0` for all $`1\leq j\leq3n-2`.
:::

:::proof "prp-virtual-seq-placement"
_Proof._ In $`\mathbb Z[[x]]`, let $`\Gamma(x)=\sum_{i=1}^{3n}c_i x^i` and $`\Sigma(x)=\sum_{j=1}^{3n}\sigma_j x^j` be the generating functions of $`\boldsymbol c` and $`\sigma`. The recurrence is equivalent to $`\Gamma(x)\equiv(1+x+x^2)\Sigma(x)\pmod{x^{3n+1}}`, or $$`\Sigma(x)\equiv\frac{\Gamma(x)}{1+x+x^2}=\frac{1-x}{1-x^3}\Gamma(x)=(1-x+x^3-x^4+\cdots)\Gamma(x)\pmod{x^{3n+1}}` Comparing coefficients gives uniqueness and the closed form for $`\sigma_j`. ◻
:::

## Canonical Meld Placements
%%%
tag := "sec-triplet-greedy"
%%%

It turns out that the non-uniqueness of virtual meld placements of a virtual hand is solely due to the relation $`3 \boldsymbol s_i = \boldsymbol t_i + \boldsymbol t_{i+1} + \boldsymbol t_{i+2}`. To eliminate this flexibility, we introduce a canonical form of meld placements that forces the number of sequences to be nonnegative and minimal. The approach was once informally touched upon in the editorial of an online programming contest ({span +nocase}[evima] 2023).

:::definition "def-canonical-meld-placement"
*Definition 6* (Canonicity).  

A (virtual) meld placement $`(\sigma,\tau)` of a (virtual) $`n`-hand $`\boldsymbol c` is _canonical_ if $`0\leq\sigma_i<3` for every $`1\leq i\leq3n-2`.
:::

If a meld placement is known a priori, the canonical placement can be explicitly obtained by the following _canonicalization_ procedure.

:::proposition "prp-meld-placement-canonicalization"
*Proposition 7* (Canonicalization).  

Let $`(\sigma,\tau)` be a (virtual) meld placement of $`\boldsymbol c\in\mathbb N^{3n}` (resp. $`\mathbb Z^{3n}`). Its _canonicalization_, defined by $$`\widehat\sigma_i=\sigma_i\bmod3
\qquad
\widehat\tau_i=\tau_i+\left\lfloor\frac{\sigma_i}{3}\right\rfloor+\left\lfloor\frac{\sigma_{i-1}}{3}\right\rfloor+\left\lfloor\frac{\sigma_{i-2}}{3}\right\rfloor` is a canonical (virtual) meld placement of $`\boldsymbol c`.
:::

:::proof "prp-meld-placement-canonicalization"
_Proof._ For each $`1\leq i\leq3n-2`, write $`\sigma_i=\widehat\sigma_i+3\lfloor\sigma_i/3\rfloor` and substitute $`\boldsymbol t_i+\boldsymbol t_{i+1}+\boldsymbol t_{i+2}` for all $`\lfloor\sigma_i/3\rfloor` copies of $`3\boldsymbol s_i`. Collecting the coefficients of each $`\boldsymbol s_i` and $`\boldsymbol t_i` yields the displayed formulas, so $`(\widehat\sigma,\widehat\tau)` is a virtual meld placement of $`\boldsymbol c` with $`0\leq\widehat\sigma_i<3`. When $`\sigma,\tau\geq\boldsymbol 0`, all terms in $`\widehat\tau_i` are nonnegative, so $`(\widehat\sigma,\widehat\tau)` is also a canonical meld placement. ◻
:::

Even without a placement known in advance, the coordinate equation $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}+3\tau_i` together with $`0\leq\sigma_i<3` uniquely determines $`\sigma_i` and $`\tau_i` from left to right for _any_ virtual hand $`\boldsymbol c\in\mathbb Z^{3n}`: at each rank $`i`, after supplying $`\sigma_{i-1}+\sigma_{i-2}` tiles to sequences already begun, the number of new sequences $`\sigma_i` is forced modulo $`3` and the remaining tiles form $`\tau_i` triplets.

:::definition "def-meldable-scan"
*Definition 8* (Triplet-greedy scan).  

For any virtual $`n`-hand $`\boldsymbol c\in\mathbb Z^{3n}`, its _triplet-greedy scan_ defines $`\sigma_1,\ldots,\sigma_{3n}\in\{0,1,2\}` and $`\tau_1,\ldots,\tau_{3n}\in\mathbb Z` recursively by initializing $`\sigma_{-1}=\sigma_0=0` and setting, for $`i=1,\ldots,3n`, $$`\sigma_i=(c_i-\sigma_{i-1}-\sigma_{i-2})\bmod3
\qquad
\tau_i=\left\lfloor\frac{c_i-\sigma_{i-1}-\sigma_{i-2}}{3}\right\rfloor=\frac{c_i-\sigma_i-\sigma_{i-1}-\sigma_{i-2}}{3}`
:::

Because the recurrence $`c_i\equiv\sigma_i+\sigma_{i-1}+\sigma_{i-2}\pmod3` coincides modulo $`3` with that of Proposition {span (reference := "prp-virtual-seq-placement") («reference-type» := "ref")}[{bpref "prp-virtual-seq-placement"}[5]], reducing $`(1+x+x^2)^{-1}=(1-x)^{-2}=\sum_{m\geq0}(m+1)x^m` modulo $`3` yields an explicit closed form for $`\sigma_j` and the following characterization of virtual meldability and meldability.

:::proposition "prp-canonical-meld-placement"
*Proposition 9* (Criterion of (virtual) meldability).  

Let $`\boldsymbol c\in\mathbb Z^{3n}` be a virtual $`n`-hand with triplet-greedy scan parameters $`\sigma_1,\ldots,\sigma_{3n}\in\{0,1,2\}` and $`\tau_1,\ldots,\tau_{3n}\in\mathbb Z`. Then for every $`1\leq j\leq3n`, $$`\sigma_j=\left(\sum_{k=1}^j(j-k+1)c_k\right)\bmod3` In particular, $`\sigma_{3n-1}=(|\boldsymbol c|_2-|\boldsymbol c|_1)\bmod3` and $`\sigma_{3n}=(|\boldsymbol c|_0-|\boldsymbol c|_2)\bmod3`. Moreover:

1. The following are equivalent:

   - $`\boldsymbol c` is virtually meldable;
   - $`\boldsymbol c` has a unique canonical virtual meld placement, namely $`((\sigma_1,\ldots,\sigma_{3n-2}),\tau)`;
   - $`\sigma_{3n-1}=\sigma_{3n}=0`;
   - $`|\boldsymbol c|_0\equiv|\boldsymbol c|_1\equiv|\boldsymbol c|_2\pmod3`;
   - $`|\boldsymbol c|\equiv0\pmod3` and $`S(\boldsymbol c)\equiv0\pmod3`.
2. $`\boldsymbol c` is meldable if and only if any of the equivalent conditions in (1) holds, and additionally, $`\tau_i\geq0` for every $`1\leq i\leq3n`. $`((\sigma_1,\ldots,\sigma_{3n-2}),\tau)` is the unique canonical meld placement of $`\boldsymbol c`.
:::

:::proof "prp-canonical-meld-placement"
_Proof._ Reducing the generating function identity of Proposition {span (reference := "prp-virtual-seq-placement") («reference-type» := "ref")}[{bpref "prp-virtual-seq-placement"}[5]] modulo $`3` gives the displayed formula for $`\sigma_j\in\{0,1,2\}` and the boundary congruences for $`\sigma_{3n-1},\sigma_{3n}`.

For (1), by Definition {span (reference := "def-meld-placement") («reference-type» := "ref")}[{bpref "def-meld-placement"}[4]] and Definition {span (reference := "def-meldable-scan") («reference-type» := "ref")}[{bpref "def-meldable-scan"}[8]], any canonical virtual meld placement of $`\boldsymbol c` must satisfy $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}+3\tau_i` with $`\sigma_i\in\{0,1,2\}` and $`\sigma_{3n-1}=\sigma_{3n}=0`. Induction on $`i` forces $`\sigma_i` and $`\tau_i` to coincide with the triplet-greedy scan parameters, so $`((\sigma_1,\ldots,\sigma_{3n-2}),\tau)` is the unique candidate, and it is a virtual meld placement if and only if $`\sigma_{3n-1}=\sigma_{3n}=0`. By Proposition {span (reference := "prp-meld-placement-canonicalization") («reference-type» := "ref")}[{bpref "prp-meld-placement-canonicalization"}[7]], $`\boldsymbol c` is virtually meldable if and only if it admits a canonical virtual meld placement. Finally, the boundary formulas show that $`\sigma_{3n-1}=\sigma_{3n}=0` is equivalent to $`|\boldsymbol c|_0\equiv|\boldsymbol c|_1\equiv|\boldsymbol c|_2\pmod3`, which by Proposition {span (reference := "prp-class-size-sum-congruence") («reference-type» := "ref")}[{bpref "prp-class-size-sum-congruence"}[2]] is equivalent to $`|\boldsymbol c|\equiv S(\boldsymbol c)\equiv0\pmod3`.

For (2), if $`\sigma_{3n-1}=\sigma_{3n}=0` and $`\tau_i\geq0` for all $`i`, then $`((\sigma_1,\ldots,\sigma_{3n-2}),\tau)` is a meld placement of $`\boldsymbol c`. Conversely, if $`\boldsymbol c` is meldable, canonicalizing any meld placement via Proposition {span (reference := "prp-meld-placement-canonicalization") («reference-type» := "ref")}[{bpref "prp-meld-placement-canonicalization"}[7]] produces a canonical meld placement, which by uniqueness in (1) must be $`((\sigma_1,\ldots,\sigma_{3n-2}),\tau)` with $`\sigma_{3n-1}=\sigma_{3n}=0` and $`\tau_i\geq0` for all $`i`. ◻
:::

Because the sequence parameters $`\sigma_i` depend only on the multiplicities modulo $`3`, we obtain the following lemma for comparing two virtual hands.

:::proposition "prp-canonical-sequence-congruence"
*Proposition 10* ().  

Let $`\boldsymbol c,\boldsymbol d\in\mathbb Z^{3n}` be virtual $`n`-hands with triplet-greedy sequence parameters $`\sigma,\sigma'`, respectively. For any $`1\leq k\leq3n`, we have $`c_i\equiv d_i\pmod3` for every $`1\leq i\leq k` if and only if $`\sigma_i=\sigma'_i` for every $`1\leq i\leq k`.
:::

:::proof "prp-canonical-sequence-congruence"
_Proof._ This follows from the recurrence in Definition {span (reference := "def-meldable-scan") («reference-type» := "ref")}[{bpref "def-meldable-scan"}[8]] (or the closed form in Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]]) together with $`c_i\equiv\sigma_i+\sigma_{i-1}+\sigma_{i-2}\pmod3`. ◻
:::

## Tile Moving
%%%
tag := "sec-tile-moving"
%%%

A recurring operation in our analysis is moving a single tile from rank $`i` to rank $`j`, which replaces $`\boldsymbol c` by $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j`. By Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]], if $`\boldsymbol c` and $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j` are both virtually meldable, their difference $`-\boldsymbol e_i+\boldsymbol e_j` is virtually meldable and has size $`0`, so $`j-i=S(-\boldsymbol e_i+\boldsymbol e_j)\equiv0\pmod3`. Thus a tile move can preserve meldability only within the same congruence class modulo $`3`.

When $`\boldsymbol c` is sequentially meldable, uniqueness of virtual sequence placements (Proposition {span (reference := "prp-virtual-seq-placement") («reference-type» := "ref")}[{bpref "prp-virtual-seq-placement"}[5]]) immediately determines how the sequence decomposition changes.

:::::proposition "prp-tile-moving"
*Proposition 11* (Sequential tile moving).  

Let $`\boldsymbol c` be a sequentially meldable $`n`-hand, and let $`i,j` be distinct ranks with $`c_i\geq1`. Then $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j` is sequentially meldable if and only if $`i\equiv j\pmod3` and the sequence placement of $`\boldsymbol c` contains at least one copy of each required sequence below. Replacing one copy of each required sequence by the corresponding replacement sequence gives the sequence placement of $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j`.

::::table +header
*
  *
    :::div +minipage
    Direction
    :::
  *
    :::div +minipage
    Required sequences
    :::
  *
    :::div +minipage
    Replacement sequences
    :::
*
  * $`i<j`
  * $`\boldsymbol s_i,\boldsymbol s_{i+3},\ldots,\boldsymbol s_{j-3}`
  * $`\boldsymbol s_{i+1},\boldsymbol s_{i+4},\ldots,\boldsymbol s_{j-2}`
*
  * $`i>j`
  * $`\boldsymbol s_{j+1},\boldsymbol s_{j+4},\ldots,\boldsymbol s_{i-2}`
  * $`\boldsymbol s_j,\boldsymbol s_{j+3},\ldots,\boldsymbol s_{i-3}`
::::
:::::

:::proof "prp-tile-moving"
_Proof._ By Proposition {span (reference := "prp-virtual-seq-placement") («reference-type» := "ref")}[{bpref "prp-virtual-seq-placement"}[5]], $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j` is virtually sequentially meldable if and only if $`-\boldsymbol e_i+\boldsymbol e_j` has equal class sizes, which holds if and only if $`i\equiv j\pmod3`. When $`i<j` and $`i\equiv j\pmod3`, the telescoping identity $`-\boldsymbol e_r+\boldsymbol e_{r+3}=\boldsymbol s_{r+1}-\boldsymbol s_r` sums over $`r=i,i+3,\ldots,j-3` to give the unique virtual sequence placement of $`-\boldsymbol e_i+\boldsymbol e_j`. Adding this to the sequence placement $`\sigma` of $`\boldsymbol c` gives the unique virtual sequence placement of $`\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j`, which is nonnegative if and only if $`\sigma_r\geq1` for each $`r=i,i+3,\ldots,j-3`. The case $`i>j` follows by reversing the ranks. ◻
:::

When $`\boldsymbol c` is meldable rather than sequentially meldable, triplets in the canonical meld placement can also absorb or supply sequences via $`\boldsymbol t_r+\boldsymbol t_{r+1}+\boldsymbol t_{r+2}=3\boldsymbol s_r`. We now characterize when a tile move preserves general meldability. Remarkably, any long-range move within a congruence class decomposes into single steps of length $`3`, and each step updates the canonical meld placement locally.

:::::proposition "prp-meldable-tile-moving-step"
*Proposition 12* (Tile moving).  

Let $`\boldsymbol c` be a meldable $`n`-hand with canonical meld placement $`(\sigma,\tau)`, and let $`1\leq r\leq3n-3` with $`c_r\geq1`. Then $`\boldsymbol c-\boldsymbol e_r+\boldsymbol e_{r+3}` is meldable if and only if one of the following $`4` mutually exclusive conditions holds; in each case, performing the indicated replacement in $`(\sigma,\tau)` directly yields the canonical meld placement of $`\boldsymbol c-\boldsymbol e_r+\boldsymbol e_{r+3}`.

::::table +header
*
  *
    :::div +minipage
    Condition
    :::
  *
    :::div +minipage
    Replacement
    :::
*
  * $`\sigma_r\geq1,\ \sigma_{r+1}\leq1`
  * $`\boldsymbol s_r\longmapsto\boldsymbol s_{r+1}`
*
  * $`\sigma_r\geq1,\ \sigma_{r+1}=2`
  * $`\boldsymbol s_r+2\boldsymbol s_{r+1}\longmapsto\boldsymbol t_{r+1}+\boldsymbol t_{r+2}+\boldsymbol t_{r+3}`
*
  * $`\sigma_r=0,\ \sigma_{r+1}\leq1,\ \tau_r,\tau_{r+1},\tau_{r+2}\geq1`
  * $`\boldsymbol t_r+\boldsymbol t_{r+1}+\boldsymbol t_{r+2}\longmapsto2\boldsymbol s_r+\boldsymbol s_{r+1}`
*
  * $`\sigma_r=0,\ \sigma_{r+1}=2,\ \tau_r\geq1`
  * $`\boldsymbol t_r+2\boldsymbol s_{r+1}\longmapsto2\boldsymbol s_r+\boldsymbol t_{r+3}`
::::

More generally, if $`j>r` with $`j\equiv r\pmod3` and $`\boldsymbol c-\boldsymbol e_r+\boldsymbol e_j` is meldable, then one of the $`4` conditions above holds at $`r`. Consequently, $`\boldsymbol c-\boldsymbol e_r+\boldsymbol e_{r+3}` is also meldable, and moving a tile from $`r` to $`j` can be carried out step by step through $`r+3,r+6,\ldots,j`, remaining meldable at every intermediate rank.
:::::

:::proof "prp-meldable-tile-moving-step"
_Proof._ For sufficiency when $`j=r+3`, in each row the replacement changes the hand by $`-\boldsymbol e_r+\boldsymbol e_{r+3}`, keeps all counts nonnegative under the stated condition, and replaces $`(\sigma_r,\sigma_{r+1})` by $`(\sigma_r-1,\sigma_{r+1}+1)`, $`(\sigma_r-1,0)`, $`(2,\sigma_{r+1}+1)`, or $`(2,0)`, respectively. All of these lie in $`\{0,1,2\}^2`, so the resulting meld placement is already canonical.

Conversely, suppose $`j>r` with $`j\equiv r\pmod3` and $`\boldsymbol c':=\boldsymbol c-\boldsymbol e_r+\boldsymbol e_j` is meldable, with canonical meld placement $`(\sigma',\tau')`. If $`\sigma_r\geq1`, the first or second row of the table holds immediately according as $`\sigma_{r+1}\leq1` or $`\sigma_{r+1}=2`. Suppose now that $`\sigma_r=0`. Since $`j\geq r+3`, the hands $`\boldsymbol c` and $`\boldsymbol c'` agree at all ranks $`k\leq r+2` except $`c'_r-c_r=-1`, so Proposition {span (reference := "prp-canonical-sequence-congruence") («reference-type» := "ref")}[{bpref "prp-canonical-sequence-congruence"}[10]] gives $`\sigma'_k=\sigma_k` for $`k<r`, while the closed form of Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]] gives $$`\sigma'_r=(\sigma_r-1)\bmod3=2
\qquad
\sigma'_{r+1}=(\sigma_{r+1}+1)\bmod3
\qquad
\sigma'_{r+2}=\sigma_{r+2}` Subtracting $`c_i=\sigma_i+\sigma_{i-1}+\sigma_{i-2}+3\tau_i` from $`c'_i=\sigma'_i+\sigma'_{i-1}+\sigma'_{i-2}+3\tau'_i` at $`i=r,r+1,r+2` (where $`\sigma'_k-\sigma_k=0` for $`k<r` and $`k=r+2`, while $`\sigma'_r-\sigma_r=2`) then yields $$`\begin{aligned}
-1 = c'_r-c_r &= 2 + 3(\tau'_r-\tau_r) \\
0 = c'_{r+1}-c_{r+1} &= (\sigma'_{r+1}-\sigma_{r+1}) + 2 + 3(\tau'_{r+1}-\tau_{r+1}) \\
0 = c'_{r+2}-c_{r+2} &= (\sigma'_{r+1}-\sigma_{r+1}) + 2 + 3(\tau'_{r+2}-\tau_{r+2})
\end{aligned}` The first equation gives $`\tau'_r-\tau_r=-1`, hence $`\tau_r\geq1`. If $`\sigma_{r+1}=2`, the fourth row holds; if $`\sigma_{r+1}\leq1`, then $`\sigma'_{r+1}-\sigma_{r+1}=1`, so the last two equations give $`\tau'_{r+1}-\tau_{r+1}=\tau'_{r+2}-\tau_{r+2}=-1`, hence $`\tau_{r+1},\tau_{r+2}\geq1`, and the third row holds. Induction on $`(j-r)/3` completes the step-by-step assertion. ◻
:::

Reversing the ranks gives the symmetric $`4`-case table for moving a tile three ranks to the left, from $`r+3` to $`r`, and shows that any leftward move from $`i` to $`j<i` with $`j\equiv i\pmod3` likewise factors into steps.

:::proposition "prp-meldable-tile-moving-interval"
*Proposition 13* (Interval property of tile moving).  

Let $`\boldsymbol c` be a meldable $`n`-hand and let $`i` be a rank with $`c_i\geq1`. Then the set of ranks $$`\{j\mid j\equiv i\pmod3\text{ and }\boldsymbol c-\boldsymbol e_i+\boldsymbol e_j\text{ is meldable}\}` forms a consecutive interval within the congruence class of $`i`.
:::

:::proof "prp-meldable-tile-moving-interval"
_Proof._ By Proposition {span (reference := "prp-meldable-tile-moving-step") («reference-type» := "ref")}[{bpref "prp-meldable-tile-moving-step"}[12]], if $`j>i` belongs to this set, then every intermediate rank $`i+3,i+6,\ldots,j` also belongs to it; by reversal, the same holds for $`j<i` and the intermediate ranks $`i-3,i-6,\ldots,j`. Since $`i` itself belongs to the set, the set is a consecutive interval in its congruence class. ◻
:::

# The Draw-Pair Relation
%%%
tag := "sec-draw-pair-relation"
%%%

To study full-sidedness, we keep track of which pairs can be used in a winning decomposition after each draw. This leads to the following definition.

:::definition "def-draw-pair-relation"
*Definition 14* (Draw-pair relation).  

Let $`\boldsymbol c` be an $`n`-hand. Its _draw-pair relation_ relates a rank $`i` to a rank $`j` precisely when $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_j` is meldable; we write $`i\to_{\boldsymbol c}j` for this relation, or simply $`i\to j` when the hand is clear. This relation can be equivalently presented as a directed graph, called the _draw-pair graph_ of $`\boldsymbol c`, with the ranks as vertices and an edge from $`i` to $`j` whenever $`i\to j`.
:::

The draw-pair relation is a convenient way to encode the winning decompositions of a hand $`\boldsymbol c` after each draw: $`i \to j` iff drawing rank $`i` admits a winning decomposition with pair $`2\boldsymbol e_j`. A rank is a waiting tile iff it has an outgoing edge, so $`\boldsymbol c` is full-sided iff every vertex has an outgoing edge. As a winning decomposition may not be unique, a rank $`i` may admit an outdegree greater than $`1`. For example, the $`(2,2)`-winning hand $`(2,2,2,2,0,0)` admits $`2 \boldsymbol e_1` and $`2 \boldsymbol e_4` as its winning pairs. Note that loops are allowed in the draw-pair graph. A direct observation is that a rank $`i` can only point to itself if $`c_i \geq 1`, or another rank $`j` if $`c_j \geq 2`.

More restrictions arise when one considers the congruence classes of the ranks.

:::proposition "prp-draw-pair-congruence"
*Proposition 15* ().  

If $`i\to j` in the draw-pair graph of a hand $`\boldsymbol c`, then $`i+j\equiv-S(\boldsymbol c)\pmod3`.
:::

:::proof "prp-draw-pair-congruence"
_Proof._ If $`i\to j`, then $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_j` is meldable, hence by Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]] we have $`S(\boldsymbol c)+i-2j\equiv0\pmod3`. ◻
:::

Write $`s:=S(\boldsymbol c)\bmod3`, then the congruence class of a draw determines the class of its winning pair via the map $`r\mapsto-s-r` on the three congruence classes. Note that this map fixes $`s` and exchanges the other two classes.

:::definition "def-fixed-interchanging-classes"
*Definition 16* ().  

For an $`n`-hand $`\boldsymbol c`, the class $`s:=S(\boldsymbol c)\bmod3` is called the _fixed class_ of $`\boldsymbol c`. The other two classes, denoted by $`x` and $`y` in either order, are called the _interchanging classes_ of $`\boldsymbol c`.
:::

By Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]], edges starting in the fixed class end in that class, whereas edges starting in either interchanging class end in the other. The draw-pair graph therefore consists of a directed graph on the fixed class and a directed bipartite graph between the interchanging classes. No edges may occur between the two parts. In particular, self loops can only occur in the fixed class.

We record a congruence relation on the sizes of the classes for future reference.

:::proposition "prp-class-size-congruence"
*Proposition 17* ().  

Let $`\boldsymbol c` be an $`n`-hand with $`|\boldsymbol c|\equiv1\pmod3`, fixed class $`s`, and interchanging classes $`x,y`. Then $`|\boldsymbol c|_x+1\equiv|\boldsymbol c|_y+1\equiv|\boldsymbol c|_s\pmod3`. In particular, this holds for every $`(n,m)`-wait.
:::

:::proof "prp-class-size-congruence"
_Proof._ Choose any rank $`r` in the fixed class $`s`. Then the virtual hand $`\boldsymbol c-\boldsymbol e_r` satisfies $`|\boldsymbol c-\boldsymbol e_r|=|\boldsymbol c|-1\equiv0\pmod3` and $`S(\boldsymbol c-\boldsymbol e_r)=S(\boldsymbol c)-r\equiv0\pmod3`, so Proposition {span (reference := "prp-class-size-sum-congruence") («reference-type» := "ref")}[{bpref "prp-class-size-sum-congruence"}[2]] gives $`|\boldsymbol c|_s-1\equiv|\boldsymbol c|_x\equiv|\boldsymbol c|_y\pmod3`. ◻
:::

:::div "exm-draw-pair-nine-gates" +example
*Example 18* (Draw-pair relation of $`\mathbf A_n`).  

For $`\mathbf A_n=(3,1^{3n-2},3)`, the fixed class is $`s=2`, and the interchanging classes are $`0` and $`1`. Its draw-pair relation consists exactly of $$`\begin{aligned}
i&\to1 &  \text{ for all } & i\equiv0\pmod3 \\
i&\to3n & \text{ for all } & i\equiv1\pmod3 \\
i&\to i &  \text{ for all } & i\equiv2\pmod3
\end{aligned}` Indeed, $`\mathbf A_n-2\boldsymbol e_1-2\boldsymbol e_{3n}=(1,\ldots,1)` admits a sequence decomposition $`\boldsymbol s_1+\boldsymbol s_4+\cdots+\boldsymbol s_{3n-2}`. By Proposition {span (reference := "prp-tile-moving") («reference-type» := "ref")}[{bpref "prp-tile-moving"}[11]], moving its tile of rank $`1` to any rank $`i\equiv1\pmod3` preserves sequential meldability. Adding the triplet $`\boldsymbol t_1` gives a meld decomposition of $`\mathbf A_n+\boldsymbol e_i-2\boldsymbol e_{3n}`, proving the second family of edges. Reversing the ranks proves the first. For $`i\equiv2\pmod3`, the hand $`\mathbf A_n-\boldsymbol e_i` consists of the two endpoint triplets and the intervals of single tiles from $`2` to $`i-1` and from $`i+1` to $`3n-1`. Both intervals have lengths divisible by $`3`, so they split into sequences, proving $`i\to i`. Finally, the congruence condition and the fact that only ranks $`1` and $`3n` have multiplicity at least $`2` exclude all other edges.
:::

## Incoming Intervals and Two-Pair Decompositions
%%%
tag := "incoming-intervals-and-two-pair-decompositions"
%%%

We now study the structure of the draw-pair graph to understand the structure of full-sided waits. Note that by fixing a winning pair $`2\boldsymbol e_q` and varying the draw $`p`, the hands $`\boldsymbol c+\boldsymbol e_p-2\boldsymbol e_q` and $`\boldsymbol c+\boldsymbol e_{p'}-2\boldsymbol e_q` differ by a single tile move, so that our tile-moving results from Section {span (reference := "sec-tile-moving") («reference-type» := "ref")}[{ref "sec-tile-moving"}[3.3]] apply directly. This idea ultimately leads to a decomposition theorem for full-sided waits. As a first consequence of Proposition {span (reference := "prp-meldable-tile-moving-interval") («reference-type» := "ref")}[{bpref "prp-meldable-tile-moving-interval"}[13]], the draws that can use $`2\boldsymbol e_q` form a consecutive interval in their congruence class.

:::proposition "prp-incoming-interval"
*Proposition 19* (Incoming interval property).  

Let $`\boldsymbol c` be an $`n`-hand and let $`q` be a rank. Then the set of incoming neighbors $$`I_q:=\{p\mid p\to_{\boldsymbol c}q\}` forms a consecutive interval within the congruence class $`(-S(\boldsymbol c)-q)\bmod3`.
:::

:::proof "prp-incoming-interval"
_Proof._ By Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]], every $`p\in I_q` satisfies $`p\equiv-S(\boldsymbol c)-q\pmod3`. If $`|I_q|\leq1`, the assertion is immediate. Otherwise, choose $`p\in I_q` with $`p\neq q`, and set $`\boldsymbol d:=\boldsymbol c+\boldsymbol e_p-2\boldsymbol e_q`. Then $`\boldsymbol d` is meldable and $`d_p=c_p+1\geq1`. For any rank $`k\equiv p\pmod3`, we have $`\boldsymbol c+\boldsymbol e_k-2\boldsymbol e_q=\boldsymbol d-\boldsymbol e_p+\boldsymbol e_k`, so $`k\in I_q` if and only if $`\boldsymbol d-\boldsymbol e_p+\boldsymbol e_k` is meldable. The conclusion now follows from Proposition {span (reference := "prp-meldable-tile-moving-interval") («reference-type» := "ref")}[{bpref "prp-meldable-tile-moving-interval"}[13]]. ◻
:::

In Example {span (reference := "exm-draw-pair-nine-gates") («reference-type» := "ref")}[{ref "exm-draw-pair-nine-gates" (domain := pandocAnchor)}[18]], the bidirectional edge $`1\leftrightarrow3n` came from decomposing $`\mathbf A_n` into two pairs $`2\boldsymbol e_1+2\boldsymbol e_{3n}` and a meldable hand. The same phenomenon occurs for all eight families of full-sided $`(n,n+1)`-waits in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]]. This motivates the following definition.

:::definition "def-two-pair-decomposition"
*Definition 20* (Two-pair decomposition).  

A _two-pair decomposition_ of an $`n`-hand $`\boldsymbol c` is a decomposition $`\boldsymbol c=2\boldsymbol e_p+2\boldsymbol e_q+\boldsymbol d`, where $`1\leq p,q\leq3n` are distinct and $`\boldsymbol d` is meldable.
:::

The following proposition shows that each two-pair decomposition exactly corresponds to a bidirectional edge in the draw-pair relation, just as a decomposition $`\boldsymbol c=\boldsymbol e_q+\boldsymbol d` with $`\boldsymbol d` meldable corresponds to a self-loop $`q\to q`.

:::proposition "prp-bidirectional-two-pair"
*Proposition 21* (Bidirectional edges and two-pair decompositions).  

Let $`\boldsymbol c` be an $`n`-hand and let $`p,q` be distinct ranks. Then $`p\to q` and $`q\to p` if and only if $`\boldsymbol c` admits a two-pair decomposition $`\boldsymbol c=2\boldsymbol e_p+2\boldsymbol e_q+\boldsymbol d`.
:::

:::proof "prp-bidirectional-two-pair"
_Proof._ If $`\boldsymbol c=2\boldsymbol e_p+2\boldsymbol e_q+\boldsymbol d` with $`\boldsymbol d` meldable, then $`\boldsymbol c+\boldsymbol e_p-2\boldsymbol e_q=\boldsymbol d+\boldsymbol t_p` and $`\boldsymbol c-2\boldsymbol e_p+\boldsymbol e_q=\boldsymbol d+\boldsymbol t_q` are meldable, giving both edges.

Conversely, suppose $`p\to q` and $`q\to p`. The hands $`\boldsymbol u:=\boldsymbol c+\boldsymbol e_p-2\boldsymbol e_q` and $`\boldsymbol v:=\boldsymbol c-2\boldsymbol e_p+\boldsymbol e_q` are meldable and congruent coordinatewise modulo $`3`. By Proposition {span (reference := "prp-canonical-sequence-congruence") («reference-type» := "ref")}[{bpref "prp-canonical-sequence-congruence"}[10]], their canonical meld placements have the same sequence part, hence a triplet $`\boldsymbol t_p` can be removed from the canonical decomposition of $`\boldsymbol u` to give a meld decomposition of $`\boldsymbol d=\boldsymbol u-\boldsymbol t_p=\boldsymbol c-2\boldsymbol e_p-2\boldsymbol e_q`. This gives the required two-pair decomposition. ◻
:::

We next show that in any hand, two consecutive edges $`i\to q` and $`q\to j` force a bidirectional edge between $`q` and some rank between $`i` and $`j`. The key observation is that a single-step tile move from rank $`r` to $`r+3` never destroys existing triplets in the canonical meld placement unless a triplet at $`r` itself is consumed.

:::proposition "prp-moving-preserves-triplets"
*Proposition 22* ().  

Let $`\boldsymbol h` be a meldable $`n`-hand with canonical meld placement $`(\sigma,\tau)`, and let $`1\leq r\leq3n-3` with $`h_r\geq1`. If $`\tau_r=0` and $`\boldsymbol h-\boldsymbol e_r+\boldsymbol e_{r+3}` is meldable with canonical meld placement $`(\sigma',\tau')`, then $`\tau'_k\geq\tau_k` for every $`1\leq k\leq3n`.
:::

:::proof "prp-moving-preserves-triplets"
_Proof._ Since $`\tau_r=0`, only the first two rows of the table in Proposition {span (reference := "prp-meldable-tile-moving-step") («reference-type» := "ref")}[{bpref "prp-meldable-tile-moving-step"}[12]] can occur. Neither replacement removes any triplet, so every triplet in $`(\sigma,\tau)` is preserved in $`(\sigma',\tau')`. ◻
:::

:::proposition "prp-consecutive-edges"
*Proposition 23* ().  

Let $`\boldsymbol c` be an $`n`-hand. If $`i\to q` and $`q\to j`, then $`i\equiv j\pmod3`, and there exists a rank $`r` satisfying $$`\min\{i,j\}\leq r\leq\max\{i,j\}
\qquad
r\equiv i\equiv j\pmod3` such that $`r\to q` and $`q\to r`. Here $`r=q` is allowed, in which case $`q\to q` is a self-loop.
:::

:::proof "prp-consecutive-edges"
_Proof._ By Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]], $`i+q\equiv-S(\boldsymbol c)\equiv q+j\pmod3`, so $`i\equiv j\pmod3`. If $`i=j`, taking $`r=i` gives the claim. By reversing the ranks if necessary, we may assume $`i<j`.

For each $`k=i,i+3,\ldots,j`, put $`\boldsymbol h_k:=\boldsymbol c+\boldsymbol e_q+\boldsymbol e_k`. Since $`i\to q`, the hand $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_q` is meldable; adding $`\boldsymbol t_q` shows that $`\boldsymbol h_i` is meldable, and by Proposition {span (reference := "prp-meld-placement-canonicalization") («reference-type» := "ref")}[{bpref "prp-meld-placement-canonicalization"}[7]] its canonical meld placement contains at least one copy of $`\boldsymbol t_q`. Likewise, $`q\to j` implies that $`\boldsymbol h_j=\boldsymbol c+\boldsymbol e_q-2\boldsymbol e_j+\boldsymbol t_j` is meldable and its canonical meld placement contains $`\boldsymbol t_j`.

Since $`\boldsymbol h_j=\boldsymbol h_i-\boldsymbol e_i+\boldsymbol e_j`, Proposition {span (reference := "prp-meldable-tile-moving-step") («reference-type» := "ref")}[{bpref "prp-meldable-tile-moving-step"}[12]] shows that every intermediate hand $`\boldsymbol h_k` is meldable. Let $`r\in\{i,i+3,\ldots,j\}` be the smallest rank whose canonical meld placement of $`\boldsymbol h_r` contains $`\boldsymbol t_r`; such a rank exists because $`\boldsymbol h_j` has this property. For each step from $`k` to $`k+3` prior to $`r`, the canonical meld placement of $`\boldsymbol h_k` has no triplet at $`k`, so Proposition {span (reference := "prp-moving-preserves-triplets") («reference-type» := "ref")}[{bpref "prp-moving-preserves-triplets"}[22]] ensures that all existing triplets—and in particular $`\boldsymbol t_q`—are preserved. At $`k=r`, the canonical meld placement of $`\boldsymbol h_r` therefore contains both $`\boldsymbol t_q` and $`\boldsymbol t_r`. Removing $`\boldsymbol t_q` and $`\boldsymbol t_r` respectively shows that $$`\boldsymbol h_r-\boldsymbol t_q=\boldsymbol c+\boldsymbol e_r-2\boldsymbol e_q
\qquad
\boldsymbol h_r-\boldsymbol t_r=\boldsymbol c+\boldsymbol e_q-2\boldsymbol e_r` are both meldable, so $`r\to q` and $`q\to r`. ◻
:::

Applying Proposition {span (reference := "prp-consecutive-edges") («reference-type» := "ref")}[{bpref "prp-consecutive-edges"}[23]] to a full-sided wait shows that every rank actually used as a winning pair must either have a self-loop or lie on a bidirectional edge, yielding the following two-pair decomposition theorem for all full-sided waits.

:::proposition "prp-two-pair"
*Proposition 24* (Two-pair decomposition of full-sided waits).  

Let $`\boldsymbol c` be a full-sided $`(n,m)`-wait.

1. Every rank $`q` with at least one incoming edge ($`I_q\neq\emptyset`) either has a self-loop $`q\to q` or lies on a bidirectional edge $`q\leftrightarrow r` for some $`r\neq q`.
2. Every rank $`q` in an interchanging class with $`I_q\neq\emptyset` lies on a bidirectional edge $`q\leftrightarrow r` with $`r` in the other interchanging class, and therefore participates in a two-pair decomposition $`\boldsymbol c=2\boldsymbol e_q+2\boldsymbol e_r+\boldsymbol d`, where $`\boldsymbol d` is $`(n,m-1)`-meldable. In particular, every full-sided $`(n,m)`-wait $`\boldsymbol c` admits such a two-pair decomposition.
:::

:::proof "prp-two-pair"
_Proof._ For (1), suppose $`i\to q`. By full-sidedness, $`q` also has an outgoing edge $`q\to j`. Applying Proposition {span (reference := "prp-consecutive-edges") («reference-type» := "ref")}[{bpref "prp-consecutive-edges"}[23]] to $`i\to q` and $`q\to j` gives a rank $`r` with $`r\to q` and $`q\to r`, which is a self-loop if $`r=q` and a bidirectional edge if $`r\neq q`.

For (2), if $`q` lies in an interchanging class, then by Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]] every rank pointing to or from $`q` lies in the other interchanging class, so $`r\neq q` in (1). Applying Proposition {span (reference := "prp-bidirectional-two-pair") («reference-type» := "ref")}[{bpref "prp-bidirectional-two-pair"}[21]] to $`q\leftrightarrow r` gives $`\boldsymbol c=2\boldsymbol e_q+2\boldsymbol e_r+\boldsymbol d` with $`\boldsymbol d` meldable, and $`|\boldsymbol d|=|\boldsymbol c|-4=3(m-1)` shows that $`\boldsymbol d` is $`(n,m-1)`-meldable. Finally, any draw $`i` in one interchanging class must have an outgoing edge $`i\to q` to some rank $`q` in the other interchanging class, ensuring that such a rank $`q` with $`I_q\neq\emptyset` exists. ◻
:::

:::div +remark
_Remark 1_.  Whereas we will see in Section {span (reference := "sec-classification") («reference-type» := "ref")}[{ref "sec-classification"}[5]] that the two-pair decomposition is unique for $`m=n+1` when $`n\geq2`, it need not be unique when $`m>n+1`. For example, $`\boldsymbol c=(0,2,2,4,2,3)` is a full-sided $`(2,4)`-wait: draws $`1,2,3,4,5,6` admit winning pairs at ranks $`5,4,6,2,4,6`, respectively. Both ranks $`2` and $`5` in the interchanging class $`2` have incoming edges, giving the two distinct decompositions $$`\boldsymbol c = 2\boldsymbol e_2+2\boldsymbol e_4+(2\boldsymbol s_3+\boldsymbol t_6) = 2\boldsymbol e_4+2\boldsymbol e_5+(2\boldsymbol s_2+\boldsymbol t_6)`

In the fixed class, it is possible for a rank $`q` to have a nonempty incoming interval $`I_q` with $`q\not\in I_q`. For instance, in the full-sided $`(3,7)`-wait $`(2,2,2,3,3,2,4,1,3)` with fixed class $`0`, rank $`9` has $`I_9 = \{3,6\}`.
:::

# Classification of Full-Sided $`(n,m)`-Waits, $`m \le n+1`
%%%
tag := "sec-classification"
%%%

## Interior Positivity
%%%
tag := "interior-positivity"
%%%

We now establish a key positivity property of full-sided waits: the multiplicities of all interior ranks are positive. This begins with the fact that a rank with multiplicity $`0` separates the melds on its two sides, which we already used once in Example {span (reference := "exm-draw-pair-nine-gates") («reference-type» := "ref")}[{ref "exm-draw-pair-nine-gates" (domain := pandocAnchor)}[18]]. We record it here for later use.

:::proposition "prp-meldable-split"
*Proposition 25* (Split at a missing rank).  

Let $`\boldsymbol c` be an $`n`-hand, $`1 \leq k \leq 3n`, and suppose $`c_k=0`. Write $`\boldsymbol c=\boldsymbol c_L+\boldsymbol c_R`, where $`\boldsymbol c_L=(c_1,\ldots,c_{k-1},0,\ldots,0)` and $`\boldsymbol c_R=(0,\ldots,0,c_{k+1},\ldots,c_{3n})`. Then $`\boldsymbol c` is meldable if and only if both $`\boldsymbol c_L` and $`\boldsymbol c_R` are meldable.
:::

:::proposition "prp-waits-across-missing-rank"
*Proposition 26* ().  

Let $`\boldsymbol c` be an $`(n,m)`-wait, $`1\leq k\leq3n`, and suppose $`c_k=0`. Split at $`k` as in Proposition {span (reference := "prp-meldable-split") («reference-type» := "ref")}[{bpref "prp-meldable-split"}[25]] to obtain $`\boldsymbol c_L,\boldsymbol c_R`. Suppose there are two waiting tiles of $`\boldsymbol c` of rank $`a`, $`b` with $`a<k<b`. Then $`|\boldsymbol c_L|\equiv|\boldsymbol c_R|\equiv2\pmod3`, and every relation $`i\to_{\boldsymbol c}j` with $`i\neq k` satisfies:

- If $`i<k`, then $`j>k`, $`\boldsymbol c_L+\boldsymbol e_i` is meldable, and $`i\equiv-S(\boldsymbol c_L)\pmod3`.
- If $`i>k`, then $`j<k`, $`\boldsymbol c_R+\boldsymbol e_i` is meldable, and $`i\equiv-S(\boldsymbol c_R)\pmod3`.

That is, the pair $`2 \boldsymbol e_j` is always taken from the opposite side of $`k` from the draw $`i`, and the congruence class of $`i` is determined by the hand on its side.
:::

:::proof "prp-waits-across-missing-rank"
_Proof._ Choose $`u,v` with $`a\to u` and $`b\to v`. Since $`c_k=0` and $`a,b\neq k`, we have $`u,v\neq k`. Applying Proposition {span (reference := "prp-meldable-split") («reference-type» := "ref")}[{bpref "prp-meldable-split"}[25]] to $`\boldsymbol c+\boldsymbol e_a-2\boldsymbol e_u` gives $$`(|\boldsymbol c_L|,|\boldsymbol c_R|)\equiv
\begin{cases}
(1,0) & u<k \\
(2,2) & u>k
\end{cases}
\pmod3` Applying it to $`\boldsymbol c+\boldsymbol e_b-2\boldsymbol e_v` instead gives $$`(|\boldsymbol c_L|,|\boldsymbol c_R|)\equiv
\begin{cases}
(2,2) & v<k \\
(0,1) & v>k
\end{cases}
\pmod3` The only common possibility is $`(|\boldsymbol c_L|,|\boldsymbol c_R|)\equiv(2,2)\pmod3`.

Now let $`i\to j` with $`i<k`. Again $`j\neq k`. If $`j<k`, then Proposition {span (reference := "prp-meldable-split") («reference-type» := "ref")}[{bpref "prp-meldable-split"}[25]] makes $`\boldsymbol c_R` meldable, contradicting $`|\boldsymbol c_R|\equiv2\pmod3`. Thus $`j>k`, and Proposition {span (reference := "prp-meldable-split") («reference-type» := "ref")}[{bpref "prp-meldable-split"}[25]] again makes $`\boldsymbol c_L+\boldsymbol e_i` meldable. By Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]], $`S(\boldsymbol c_L)+i\equiv0\pmod3`. The case $`i>k` is symmetric. ◻
:::

:::proposition "prp-interior-positive"
*Proposition 27* (Interior positivity).  

Every full-sided $`(n,m)`-wait $`\boldsymbol c` satisfies $`c_i\geq1` for $`2\leq i\leq3n-1`.
:::

:::proof "prp-interior-positive"
_Proof._ Suppose $`c_k=0` for some $`2\leq k\leq3n-1`. Full-sidedness supplies waiting tiles on both sides of $`k`, so Proposition {span (reference := "prp-waits-across-missing-rank") («reference-type» := "ref")}[{bpref "prp-waits-across-missing-rank"}[26]] applies. Every rank on either side is a waiting tile, but two consecutive ranks cannot belong to the same congruence class modulo $`3`. Each side therefore contains at most one rank. Thus $`k-1\leq1` and $`3n-k\leq1`, forcing $`n=1` and $`k=2`.

In this remaining case, $`c_2=0` while Proposition {span (reference := "prp-waits-across-missing-rank") («reference-type» := "ref")}[{bpref "prp-waits-across-missing-rank"}[26]] gives $`c_1\equiv c_3\equiv2\pmod3`, hence $`S(\boldsymbol c)\equiv2\pmod3`. By Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]], drawing rank $`2` must use a pair at rank $`2`, which is impossible since $`c_2=0`. ◻
:::

:::definition "def-boundary-interior-multiplicities"
*Definition 28* ().  

We call $`c_2,\ldots,c_{3n-1}` the _interior multiplicities_ and $`c_1,c_{3n}` the _boundary multiplicities_. We call congruence classes $`0` and $`1` the _boundary classes_, and class $`2` the _interior class_. Note that each boundary class contains a boundary rank and $`n-1` interior ranks, while the interior class contains $`n` interior ranks.
:::

Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]] shows that every full-sided wait has positive interior multiplicities, a first step toward the classification of full-sided waits.

## Non-Existence for $`m \le n`
%%%
tag := "non-existence-for-m-le-n"
%%%

Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]] gives a lower bound on each congruence class size: $$`|\boldsymbol c|_0\geq n-1 \qquad |\boldsymbol c|_1\geq n-1 \qquad |\boldsymbol c|_2\geq n` We shall see that strengthening these bounds rules out any full-sided $`(n,m)`-waits with $`m\leq n`.

:::proposition "prp-incoming-edges-both-sides"
*Proposition 29* ().  

Let $`\boldsymbol c` be an $`n`-hand. If $`a\to j` and $`b\to j` with $`a<j<b`, then $`c_j\geq3`.
:::

:::proof "prp-incoming-edges-both-sides"
_Proof._ The relation $`a\to j` gives $`c_j\geq2`. Suppose $`c_j=2`, and put $`\boldsymbol h=\boldsymbol c-2\boldsymbol e_j`. Then $`h_j=0`, while $`\boldsymbol h+\boldsymbol e_a` and $`\boldsymbol h+\boldsymbol e_b` are meldable. Splitting $`\boldsymbol h=\boldsymbol h_L+\boldsymbol h_R` at $`j`, Proposition {span (reference := "prp-meldable-split") («reference-type» := "ref")}[{bpref "prp-meldable-split"}[25]] shows that both $`\boldsymbol h_L+\boldsymbol e_a` and $`\boldsymbol h_L` are meldable. This forces $`|\boldsymbol h_L|+1\equiv|\boldsymbol h_L|\equiv0\pmod3`, a contradiction. ◻
:::

:::proposition "prp-class-size-lower-bounds"
*Proposition 30* (Lower bounds on congruence class sizes).  

Let $`\boldsymbol c` be a full-sided $`(n,m)`-wait with fixed class $`s` and interchanging classes $`x,y`. Then $$`|\boldsymbol c|_s\geq n \qquad |\boldsymbol c|_x\geq n+1 \qquad |\boldsymbol c|_y\geq n+1`
:::

:::proof "prp-class-size-lower-bounds"
_Proof._ Suppose $`|\boldsymbol c|_s<n`. Then $`s` is a boundary class, the boundary multiplicity in class $`s` is $`0`, and every interior multiplicity in that class is $`1`. Drawing that boundary rank completes a winning hand, forcing a pair in class $`s` by Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]]. But every multiplicity in class $`s` is now $`1`, a contradiction. Hence $`|\boldsymbol c|_s\geq n`.

By Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]], every draw in class $`x` must use a winning pair from class $`y`, so some rank $`q\equiv y\pmod3` satisfies $`c_q\geq2`. Suppose $`|\boldsymbol c|_y\leq n`. If $`y` is the interior class, then $`|\boldsymbol c|_y = n` and every interior multiplicity in class $`y` is $`1`, contradicting $`c_q\geq2`. Hence $`y` is a boundary class. To ensure the existence of $`c_q\geq2` against Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]] and $`|\boldsymbol c|_y\leq n`, the boundary multiplicity in class $`y` must be $`0`, and $`q` is the unique rank of multiplicity $`2` in its class, with all other interior multiplicities being $`1`. Consequently, as $`\boldsymbol c` is a full-sided wait, $`i\to q` for every $`i\equiv x\pmod3`.

Since $`q` is an interior rank of boundary class $`y`, we have $`3\leq q\leq3n-2`. Choose $`a\in\{q-2,q-1\}` and $`b\in\{q+1,q+2\}` with $`a\equiv b\equiv x\pmod3`. Then $`a\to q` and $`b\to q` with $`a<q<b`, so Proposition {span (reference := "prp-incoming-edges-both-sides") («reference-type» := "ref")}[{bpref "prp-incoming-edges-both-sides"}[29]] gives $`c_q\geq3`, contradicting $`c_q=2`. Thus $`|\boldsymbol c|_y\geq n+1`. $`|\boldsymbol c|_x\geq n+1` follows by symmetry. ◻
:::

:::div +remark
_Remark 2_.  Each bound is sharp for every $`n`. The fixed-class bound is attained by $`\mathbf A_n`, where the fixed class is $`2` and $$`|\mathbf A_n|_0=|\mathbf A_n|_1=n+2 \qquad |\mathbf A_n|_2=n` For $`n=1`, the hand $`(2,3,2)` attains both interchanging-class bounds. For $`n\geq2`, the hand $`\boldsymbol c=(0,3,3,3,1^{3n-5},3)` is a full-sided $`(n,n+2)`-wait with fixed class $`2` and $`|\boldsymbol c|_1=n+1`. Indeed, its draw-pair relation contains $`i\to4` for $`i\equiv0\pmod3`, $`i\to3n` for $`i\equiv1\pmod3`, and $`i\to i` for $`i\equiv2\pmod3`, as can be checked by direct meld decompositions.
:::

:::proposition "prp-no-m-le-n-full-wait"
*Proposition 31* ().  

For every $`n\geq1` and $`0\leq m\leq n`, no full-sided $`(n,m)`-wait exists.
:::

:::proof "prp-no-m-le-n-full-wait"
_Proof._ If $`\boldsymbol c` is a full-sided $`(n,m)`-wait, then Proposition {span (reference := "prp-class-size-lower-bounds") («reference-type» := "ref")}[{bpref "prp-class-size-lower-bounds"}[30]] gives $$`3m+1=|\boldsymbol c|=|\boldsymbol c|_s+|\boldsymbol c|_x+|\boldsymbol c|_y\geq n+(n+1)+(n+1)=3n+2` Hence $`m>n`. ◻
:::

## The Case $`m = n+1`
%%%
tag := "the-case-m-n1"
%%%

We now specialize to the classical case $`m=n+1`, where a full-sided $`(n,n+1)`-wait has size $`3n+4`. The bounds of Proposition {span (reference := "prp-class-size-lower-bounds") («reference-type» := "ref")}[{bpref "prp-class-size-lower-bounds"}[30]] leave little freedom in the three class sizes. We first determine these sizes and the possible winning pairs for $`n\geq2`, then use Proposition {span (reference := "prp-tile-moving") («reference-type» := "ref")}[{bpref "prp-tile-moving"}[11]] to recover the eight families. The case $`n=1` will be treated separately in the proof of Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]].

:::proposition "prp-class-sizes-n-plus-one"
*Proposition 32* (Sizes of congruence classes).  

Let $`n\geq2`, and let $`\boldsymbol c` be a full-sided $`(n,n+1)`-wait with fixed class $`s` and interchanging classes $`x,y`. Then $`|\boldsymbol c|_s=n` and $`|\boldsymbol c|_x=|\boldsymbol c|_y=n+2`.
:::

:::proof "prp-class-sizes-n-plus-one"
_Proof._ By Proposition {span (reference := "prp-class-size-congruence") («reference-type» := "ref")}[{bpref "prp-class-size-congruence"}[17]], $`|\boldsymbol c|_x+1\equiv|\boldsymbol c|_y+1\equiv|\boldsymbol c|_s\pmod3`. Together with Proposition {span (reference := "prp-class-size-lower-bounds") («reference-type» := "ref")}[{bpref "prp-class-size-lower-bounds"}[30]] and $`|\boldsymbol c|=3n+4`, this leaves precisely $$`(|\boldsymbol c|_s,|\boldsymbol c|_x,|\boldsymbol c|_y)=(n,n+2,n+2)
\quad\text{or}\quad(n+2,n+1,n+1)` Suppose the second possibility holds. Let $`i\equiv x\pmod3` be any rank and $`j` any rank with $`i\to j`, so $`j\equiv y\pmod3`. In $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_j`, class $`y` has size $`n-1`, while classes $`x` and $`s` each have size $`n+2`. Every meld decomposition therefore has at most $`n-1` sequences and contains at least one triplet in each of classes $`x` and $`s`. Thus, in terms of the original multiplicities, either rank $`i` has multiplicity at least $`2` or another rank in class $`x` has multiplicity at least $`3`; some rank in the fixed class must also have multiplicity at least $`3`. Exchanging $`x` and $`y` gives the corresponding requirements for every draw in class $`y`.

If $`s\neq2`, the interior class is an interchanging class of size $`n+1`. By Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]], it has one multiplicity $`2` and all others $`1`. Since $`n\geq2`, choose a rank $`i` of multiplicity $`1` in this class, then $`c_i<2` and every other multiplicity in the class is less than $`3`, contradicting the preceding requirement if we draw $`i`.

If $`s=2`, the fixed class is the interior class and has size $`n+2`. We have shown that some rank $`r` in this class has $`c_r\geq3`. Since all its $`n` multiplicities are positive, necessarily $`c_r=3` and every other multiplicity in this class is $`1`. As every draw in the interchanging classes requires a triplet in the fixed class (which we have shown above), that triplet must be $`\boldsymbol t_r`. The hand $`\boldsymbol h=\boldsymbol c-\boldsymbol t_r` therefore still waits on every rank in the interchanging classes, but $`h_r=0`. The ranks $`r-1` and $`r+1` are waiting tiles on opposite sides of $`r`. Moreover, since $`3n\geq6`, at least one of $`r-2` and $`r+2` is a valid rank. Together with its adjacent rank $`r-1` or $`r+1`, it gives two waiting tiles in different congruence classes on the same side of $`r`, contradicting Proposition {span (reference := "prp-waits-across-missing-rank") («reference-type» := "ref")}[{bpref "prp-waits-across-missing-rank"}[26]]. ◻
:::

:::div +remark
_Remark 3_.  The assumption $`n\geq2` is necessary: the full-sided $`(1,2)`-wait $`(2,3,2)` in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] has $`(|\boldsymbol c|_s,|\boldsymbol c|_x,|\boldsymbol c|_y)=(3,2,2)`.
:::

:::proposition "prp-unique-pair-ranks"
*Proposition 33* (Two pillars).  

With $`\boldsymbol c, x,y,s` and the hypotheses of Proposition {span (reference := "prp-class-sizes-n-plus-one") («reference-type» := "ref")}[{bpref "prp-class-sizes-n-plus-one"}[32]]:

1. There are two unique ranks $`p\equiv x \pmod 3` and $`q\equiv y\pmod3` with $`c_p,c_q\geq2`. In fact, $`c_p,c_q\geq3`.
2. In the fixed class $`s`, there is at most one rank of multiplicity $`2`, and all other multiplicities are less than $`2`.
3. For every $`i\equiv s\pmod3`, each winning decomposition of $`\boldsymbol c+\boldsymbol e_i` consists of a pair in class $`s`, the two triplets $`\boldsymbol t_p,\boldsymbol t_q`, and $`n-1` sequences.
:::

:::proof "prp-unique-pair-ranks"
_Proof._ For (2), it follows directly from $`|\boldsymbol c|_s=n` and Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]].

For (1) and (3), consider a draw in the fixed class. After removing its winning pair (which also lies in this class), the class has size $`n-1`, so there are at most $`n-1` sequences. Each interchanging class has size $`n+2` and must therefore contribute at least a triplet. As both the draw and the winning pair are taken from the fixed class, some rank in each interchanging class has multiplicity at least $`3` in the original hand. This proves the existence of $`p` and $`q` such that $`c_p,c_q\geq3`. By $`|\boldsymbol c|_x=|\boldsymbol c|_y=n+2` and Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]], no other rank in either interchanging class may have multiplicity greater than $`2`, and $`c_p, c_q \leq 4`. To summarize, we have shown that $`p` and $`q` are unique in their respective interchanging classes with multiplicity at least $`3`, partially proving (1). Also, $`\boldsymbol t_p` and $`\boldsymbol t_q` must appear exactly once in every winning decomposition of a fixed-class draw, squeezing the remaining sequences to obtain the maximum number $`n-1`. This proves (3).

For the strengthened uniqueness assertion $`c_p,c_q\geq2` in (1), remove $`\boldsymbol t_p` and $`\boldsymbol t_q` from $`\boldsymbol c` to obtain $`\boldsymbol h=\boldsymbol c-\boldsymbol t_p-\boldsymbol t_q`. Every rank in class $`s` remains a waiting tile of $`\boldsymbol h` with its winning pair in class $`s`. Suppose class $`x` contains another rank of multiplicity at least $`2`. The bound $`|\boldsymbol c|_x=n+2` and Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]] force $`x` to be a boundary class, $`p` to be interior, and $`c_p=3`: a triplet and another pair require at least $`n+3` tiles in the interior class or when the triplet is at the boundary, and raising $`c_p` above $`3` also requires at least $`n+3` tiles. Thus $`h_p=0`. Since $`3\leq p\leq3n-2`, there are ranks $`a<p<b` in class $`s`. By Proposition {span (reference := "prp-waits-across-missing-rank") («reference-type» := "ref")}[{bpref "prp-waits-across-missing-rank"}[26]], winning pairs for these two draws must lie on opposite sides of $`p`. They both belong to class $`s`, whose multiplicities are unchanged in $`\boldsymbol h`. This requires two ranks of multiplicity at least $`2` in class $`s`, contradicting (2). Exchanging $`x` and $`y` proves the assertion for $`q`, completing (1). ◻
:::

:::div +remark
_Remark 4_.  The bound in Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (2) of at most one rank of multiplicity $`2` in the fixed class is attained by $`\mathbf D_n`, whose fixed class is $`s=1` and whose rank $`4` has multiplicity $`2`.
:::

:::proposition "prp-draw-pair-n-plus-one"
*Proposition 34* (Draw-pair relation and two-pair decomposition).  

With $`\boldsymbol c, x, y, s, p, q` and the hypotheses as in Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]]:

1.
   The draw-pair relation of $`\boldsymbol c` between the interchanging classes $`x`, $`y` is given by $$`\begin{aligned}
     i \to q & \text{ for every } i\equiv x\pmod3 \\
     j \to p & \text{ for every } j\equiv y\pmod3
     \end{aligned}`
2. $`p \leftrightarrow q` is the unique bidirectional edge in the draw-pair relation of $`\boldsymbol c`. $`\boldsymbol c` has a unique two-pair decomposition $`\boldsymbol c=2\boldsymbol e_p+2\boldsymbol e_q+\boldsymbol d`, up to exchanging $`p` and $`q`.
3. $`\boldsymbol d` is sequentially meldable by $`n` sequences. Moreover, moving a tile of $`\boldsymbol d` from $`p` to any rank in class $`x`, or from $`q` to any rank in class $`y`, preserves its sequential meldability. That is, $`\boldsymbol d-\boldsymbol e_p+\boldsymbol e_i` is sequentially meldable for every $`i\equiv x\pmod3`, and $`\boldsymbol d-\boldsymbol e_q+\boldsymbol e_i` is sequentially meldable for every $`i\equiv y\pmod3`.
:::

:::proof "prp-draw-pair-n-plus-one"
_Proof._ For (1), if $`i\equiv x\pmod3` and $`i\to j`, then Proposition {span (reference := "prp-draw-pair-congruence") («reference-type» := "ref")}[{bpref "prp-draw-pair-congruence"}[15]] gives $`j\equiv y\pmod3`. Since $`i\neq j`, we must have $`c_j\geq2`, so Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (1) forces $`j=q`. Full-sidedness ensures $`i\to q`. Exchanging $`x,y` and $`p,q` proves the other case.

For (2), by part (1) and Proposition {span (reference := "prp-bidirectional-two-pair") («reference-type» := "ref")}[{bpref "prp-bidirectional-two-pair"}[21]], it suffices to rule out possible bidirectional edges in the fixed class. Suppose $`a \to b` and $`b \to a` with $`a\neq b` in the fixed class. Then $`c_a,c_b\geq2`, contradicting Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (2). Hence the bidirectional edge and the two-pair decomposition are unique.

For (3), for any $`i\equiv p\pmod3`, consider a meld decomposition of $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_q`. Its fixed class contains $`n` tiles (by Proposition {span (reference := "prp-class-sizes-n-plus-one") («reference-type» := "ref")}[{bpref "prp-class-sizes-n-plus-one"}[32]]) and no triplet (by Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (2)). So it has exactly $`n` sequences. The remaining meld is a triplet in $`x`. By Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (1), it must be $`\boldsymbol t_p`, as $`p` is the only rank in class $`x` with multiplicity at least $`2`. Removing $`\boldsymbol t_p` leaves $`\boldsymbol d-\boldsymbol e_p+\boldsymbol e_i` as a sum of $`n` sequences. Taking $`i=p` proves the assertion for $`\boldsymbol d` itself. Symmetric arguments prove the assertions for $`q`. ◻
:::

We now prove Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]].

:::div +proof
_Proof._ *The case $`n=1`.* Each congruence class contains a single rank. The class-size bounds and congruences used in the proof of Proposition {span (reference := "prp-class-sizes-n-plus-one") («reference-type» := "ref")}[{bpref "prp-class-sizes-n-plus-one"}[32]] give $`(|\boldsymbol c|_s,|\boldsymbol c|_x,|\boldsymbol c|_y)=(1,3,3)` or $`(3,2,2)`. Their permutations are precisely the six hands in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]]. We omit the trivial verification that each is full-sided and live.

Henceforth let $`n\geq2`, and take $`p,q,\boldsymbol d` from Proposition {span (reference := "prp-draw-pair-n-plus-one") («reference-type» := "ref")}[{bpref "prp-draw-pair-n-plus-one"}[34]]. Moving the tile at $`p` to the smallest and largest ranks in its congruence class, Proposition {span (reference := "prp-draw-pair-n-plus-one") («reference-type» := "ref")}[{bpref "prp-draw-pair-n-plus-one"}[34]] with Proposition {span (reference := "prp-tile-moving") («reference-type» := "ref")}[{bpref "prp-tile-moving"}[11]] forces $`n-1` distinct sequences to occur in the unique sequence decomposition of $`\boldsymbol d`. The same applies to $`q`. Since $`\boldsymbol d` consists of only $`n` sequences, the two lists of required sequences must have at least $`n-2` sequences in common.

*The case $`s=2`.* Label $`p,q` so that $`p\equiv1` and $`q\equiv0\pmod3`. The required sequence starts are $$`\begin{array}{c|ll}
 & \text{moves to the left} & \text{moves to the right} \\
\hline
p & 2,5,\ldots,p-2 & p,p+3,\ldots,3n-5 \\
q & 4,7,\ldots,q-2 & q,q+3,\ldots,3n-3
\end{array}` Combining the left and right entries, each row of the table contains $`n-1` distinct starts. The only starts that can occur in both rows are $`4,7,\ldots,3n-5`, of which there are $`n-2`. Since at least $`n-2` starts must be shared, all of these occur in both rows, leaving exactly one unshared start in each row. The left list for $`p` and the right list for $`q` contain only unshared starts, so $`(p-1)/3\leq1` and $`(3n-q)/3\leq1`. Hence $`p\in\{1,4\}` and $`q\in\{3n-3,3n\}`.

Counting the shared starts only once, the two rows together specify $`(n-1)+(n-1)-(n-2)=n` distinct sequences. Each must occur at least once in the sequence decomposition of $`\boldsymbol d`. But that decomposition contains exactly $`n` sequences in total, so every required sequence occurs exactly once, and no other sequence occurs. Thus the table determines $`\boldsymbol d` completely. Summing these sequences gives $`\boldsymbol d=(0,1^{3n-2},0)+\boldsymbol e_p+\boldsymbol e_q`; restoring the two pairs gives $`\boldsymbol c=(0,1^{3n-2},0)+3\boldsymbol e_p+3\boldsymbol e_q`. The $`4` choices are $$`\begin{array}{c|cc}
p \operatorname{\backslash} q & 3n & 3n-3 \\
\hline
1 & \mathbf A_n & \mathbf B_n \\
4 & \mathbf B'_n & \mathbf E_n
\end{array}` For $`n=2`, the last entry is $`\mathbf E_2=(0,1,4,4,1,0)`.

*The case $`s=1`.* Label $`p,q` so that $`p\equiv0` and $`q\equiv2\pmod3`. The required sequence starts are now $$`\begin{array}{c|ll}
 & \text{moves to the left} & \text{moves to the right} \\
\hline
p & 4,7,\ldots,p-2 & p,p+3,\ldots,3n-3 \\
q & 3,6,\ldots,q-2 & q,q+3,\ldots,3n-4
\end{array}` Suppose first that $`q=2`. Then $`c_2 = c_q \geq 3`, while the other $`n-1` ranks in class $`2` have multiplicity $`1` by Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (1) and Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]]. Hence $`|\boldsymbol c|_2=n+2` forces $`c_2=3`. If $`c_1=0`, by Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (3), drawing rank $`1` requires $`\boldsymbol t_q=\boldsymbol t_2` as a triplet in the winning decomposition. But removing it leaves no tile of rank $`2`, leaving the single tile of rank $`1` impossible to form a meld or a winning pair, a contradiction. Thus $`c_1>0`. Since $`d_1=c_1`, the sequence $`\boldsymbol s_1` must occur in $`\boldsymbol d`. But when $`q=2`, the two rows of the table are disjoint and neither contains the start $`1`. Together with $`\boldsymbol s_1`, they require $`2n-1>n` sequences, a contradiction.

We therefore have $`q>2`. By Proposition {span (reference := "prp-unique-pair-ranks") («reference-type» := "ref")}[{bpref "prp-unique-pair-ranks"}[33]] (1) and Proposition {span (reference := "prp-interior-positive") («reference-type» := "ref")}[{bpref "prp-interior-positive"}[27]], $`d_2=c_2=1`, so $`\boldsymbol d` contains $`\boldsymbol s_1` or $`\boldsymbol s_2`. Neither start appears in the table. The union of the two rows consequently has at most $`n-1` starts. Each row already has $`n-1` starts, so the rows coincide. Their only possible common starts are divisible by $`3`; hence the left list for $`p` and the right list for $`q` are empty. This forces $`p=3` and $`q=3n-1`, and $$`\boldsymbol d=\boldsymbol s_3+\boldsymbol s_6+\cdots+\boldsymbol s_{3n-3}+\boldsymbol s_j
\qquad j\in\{1,2\}` Restoring $`2\boldsymbol e_3+2\boldsymbol e_{3n-1}` gives $`\mathbf C_n` when $`j=1` and $`\mathbf D_n` when $`j=2`.

*The case $`s=0`.* A reversed argument of the previous case gives $`\mathbf C'_n` and $`\mathbf D'_n`.

*Verification of the eight families.* For each of the six hands obtained in the cases $`s=2` and $`s=1`, the displayed construction of $`\boldsymbol d` contains every sequence required by the two corresponding rows. By Proposition {span (reference := "prp-tile-moving") («reference-type» := "ref")}[{bpref "prp-tile-moving"}[11]], $`\boldsymbol d-\boldsymbol e_p+\boldsymbol e_i` is sequentially meldable for every $`i\equiv p\pmod3`. Adding $`\boldsymbol t_p` and the pair $`2\boldsymbol e_q` gives a winning decomposition of $`\boldsymbol c+\boldsymbol e_i`. Exchanging $`p,q` verifies all draws in the other interchanging class.

It remains to verify draws in the fixed class. Put $`\boldsymbol h=\boldsymbol c-\boldsymbol t_p-\boldsymbol t_q`. For $`\mathbf A_n,\mathbf B_n,\mathbf B'_n,\mathbf E_n`, the hand $`\boldsymbol h` consists of one tile of each rank from $`2` to $`3n-1`. For $`\mathbf C_n`, it consists of one tile of each rank from $`1` to $`3n-2`. In either case, for a fixed-class draw $`i`, removing a pair at $`i` leaves $`\boldsymbol h-\boldsymbol e_i` as two intervals of single tiles whose lengths are divisible by $`3`. Splitting these into sequences and restoring the two triplets proves $`i\to i`.

For $`\mathbf D_n`, the hand $`\boldsymbol h` consists of $`\boldsymbol s_2` together with one tile of each rank from $`4` to $`3n-2`. If $`i\equiv1\pmod3` and $`i\geq4`, then $`\boldsymbol h-\boldsymbol e_i` consists of $`\boldsymbol s_2` and two intervals of lengths divisible by $`3`, again proving $`i\to i`. For $`i=1`, the hand $`\boldsymbol h+\boldsymbol e_1-2\boldsymbol e_4` consists of $`\boldsymbol s_1` and one tile of each rank from $`5` to $`3n-2`, an interval of length $`3n-6`. Thus $`1\to4`. Reversing the winning decompositions verifies $`\mathbf C'_n` and $`\mathbf D'_n`.

This completes the proof of Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]]. ◻
:::

:::div +remark
_Remark 5_.  By Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]], the difference of two full-sided $`(n,n+1)`-waits is virtually meldable if and only if they share the same fixed class $`s`. For $`n\geq2`, this partitions the eight families into three equivalence classes:

- $`s=2`: $`\mathbf A_n,\mathbf B_n,\mathbf B'_n,\mathbf E_n`;
- $`s=1`: $`\mathbf C_n` and $`\mathbf D_n`;
- $`s=0`: $`\mathbf C'_n` and $`\mathbf D'_n`.
:::

# Towards the General Classification of $`m>n+1`
%%%
tag := "sec-amt"
%%%

With the classical configuration $`m=n+1` completely settled, a natural next question is the general $`m>n+1` case. We pose the following problem.

:::div +problem
*Problem 35*.  Classify all full-sided $`(n,m)`-waits for $`m>n+1`. Determine the number of full-sided $`(n,m)`-waits for each $`n` and $`m`. In particular, solve the case of generalized Taiwanese Mahjong where $`m=n+2`.
:::

Full-sided waits are somewhat abundant when the tile multiplicities are large enough. In fact, we have the following result.

:::proposition "prp-full-sided-waits-abundant"
*Proposition 36* (Abundance of full-sided waits).  

Let $`\boldsymbol c` be any $`n`-hand with $`|\boldsymbol c| \equiv 1 \pmod 3` and $`\boldsymbol c \geq \boldsymbol h`, where the $`n`-hand $$`\boldsymbol h := \begin{cases}
(2,4,2) & \text{if } n=1 \\
(2,4,6,\dots,6,4,2) & \text{if } n\geq2
\end{cases}` then $`p \to_{\boldsymbol c} q` for every pair $`(p,q)` with $`p + q \equiv -S(\boldsymbol c) \pmod 3`. In particular, $`\boldsymbol c` is a full-sided wait.
:::

:::proof "prp-full-sided-waits-abundant"
_Proof._ By hypotheses, $`\boldsymbol d := \boldsymbol c+\boldsymbol e_p-2\boldsymbol e_q` has its size and rank sum congruent to $`0` modulo $`3`, so Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]] (1) gives a unique canonical virtual meld placement of $`\boldsymbol d`. Say the placement is $`(\sigma,\tau)`. By Proposition {span (reference := "prp-canonical-meld-placement") («reference-type» := "ref")}[{bpref "prp-canonical-meld-placement"}[9]] (2), to confirm that $`p \to_{\boldsymbol c} q`, it suffices to verify $`\tau_j \geq 0` for each $`j`. Indeed, $$`3\tau_j = d_j - \sigma_{j-2} - \sigma_{j-1} - \sigma_j \geq d_j - h_j \geq c_j - h_j - 2 \geq -2` since $`0 \leq \sigma_k \leq 2` for all $`1 \leq k \leq 3n-2` and $`\sigma_{-1} = \sigma_0 = \sigma_{3n-1} = \sigma_{3n} = 0`. Since $`\tau_j` is an integer, we have $`\tau_j \geq 0` for all $`j`, as desired. ◻
:::

This abundance is not a surprise, as adding melds into a wait preserves its full-sidedness. This motivates us to reduce the problem to a more manageable one by focusing on the _minimal_ full-sided waits.

:::definition "def-minimal-full-sided-wait"
*Definition 37* (Minimal full-sided wait).  

A full-sided wait $`\boldsymbol c` is _minimal_ if there does not exist a full-sided wait $`\boldsymbol c'` and a nonzero meldable hand $`\boldsymbol d` such that $`\boldsymbol c=\boldsymbol c'+\boldsymbol d`.
:::

:::div +problem
*Problem 38*.  Classify minimal full-sided $`(n,m)`-waits for all $`n` and $`m`. In particular, determine the number of minimal full-sided $`(n,m)`-waits for each $`n` and $`m`.
:::

:::div "exm-standard-mahjong" +example
*Example 39* (Standard Mahjong).  

Since no full-sided $`(n,m)`-wait exists for $`m\leq n` by Proposition {span (reference := "prp-no-m-le-n-full-wait") («reference-type» := "ref")}[{bpref "prp-no-m-le-n-full-wait"}[31]], all full-sided $`(n,n+1)`-waits classified in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] are automatically minimal. Hence there are $`0` minimal full-sided $`(n,m)`-waits for $`m\leq n`, $`8` minimal full-sided $`(n,n+1)`-waits for $`n\geq2`, and $`6` minimal full-sided $`(1,2)`-waits for $`n=1`.
:::

:::div "exm-taiwanese-mahjong" +example
*Example 40* (Taiwanese Mahjong).  

A computer search of full-sided $`(3,5)`-waits finds $`149` solutions, of which $`11` are live and $`27` are minimal, confirming (Cheng et al. 2019, sec. 6)’s result.
:::

As a first step towards these general classification problems, we fix $`n` and investigate the distribution of minimal full-sided $`(n,m)`-waits as $`m` varies. The case $`n=1` is relatively easy:

:::proposition "prp-M-m-one"
*Proposition 41* ().  

All minimal full-sided waits of order $`n=1` are given by the $`6` hands in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]] with $`m=2`.
:::

:::proof "prp-M-m-one"
_Proof._ Let $`\boldsymbol c=(c_1,c_2,c_3)` be a full-sided wait of order $`1`. Since for $`n=1` any permutation of the ranks preserves melds and full-sidedness, we may assume that rank $`2` lies in the fixed class. By Proposition {span (reference := "prp-class-size-lower-bounds") («reference-type» := "ref")}[{bpref "prp-class-size-lower-bounds"}[30]] and Proposition {span (reference := "prp-class-size-congruence") («reference-type» := "ref")}[{bpref "prp-class-size-congruence"}[17]], $$`c_2\geq1,\qquad c_1,c_3\geq2,\qquad c_2\equiv c_1+1\equiv c_3+1\pmod3` Remove triplets until $`1\leq c_2\leq3` and $`2\leq c_1,c_3\leq4`. Removing triplets preserves the multiplicities modulo $`3`, so the congruences above force the remaining hand to be $`(3,1,3)`, $`(2,3,2)`, or $`(4,2,4)`. In the last case, removing the sequence $`(1,1,1)` leaves $`(3,1,3)`. Thus, up to the initial permutation, the remaining hand is always one of the six full-sided $`(1,2)`-waits in Theorem {span (reference := "thm-main") («reference-type» := "ref")}[{bpref "thm-main"}[1]]. ◻
:::

For the general case $`n\geq2`, we already know that $`m` is bounded below by $`n+1` by Proposition {span (reference := "prp-no-m-le-n-full-wait") («reference-type» := "ref")}[{bpref "prp-no-m-le-n-full-wait"}[31]]. The following result shows that $`m` is also bounded above.

:::proposition "prp-M-m-bounds"
*Proposition 42* ().  

Fix $`n\geq1`. There is a largest permitted meld count $`M(n)` for a minimal full-sided $`(n,m)`-wait to exist. Moreover, $`2n\leq M(n)<8n`.
:::

:::proof "prp-M-m-bounds"
_Proof._ Say $`\boldsymbol c` is a minimal full-sided $`(n,m)`-wait. In the canonical meld placement of any winning decomposition $`\boldsymbol c+\boldsymbol e_i-2\boldsymbol e_j`, sequences use at most $`2+2+2=6` tiles at any rank $`k` and the winning pair uses at most $`2`, so any rank with $`c_k\geq9` would contribute a removable triplet $`\boldsymbol t_k` across all draws. Thus every minimal full-sided wait satisfies $`c_k\leq8` at each rank. Hence $`M(n)` exists and $`M(n)<8n`.

For a lower bound, one can check that the $`n`-hand $`(3,2^{3n-1})` is a minimal full-sided $`(n,2n)`-wait, giving $`M(n)\geq2n`. ◻
:::

A precise determination of $`M(n)` requires more work. Using exhaustive computer search for small $`n`, we found two families of minimal full-sided waits of even order $`n=2a+2` and odd order $`n=2a+3` ($`a\geq0`), $$`\begin{aligned}
\boldsymbol u_a &= (2,4,6,3,(5,4)^{3a},2,2) \\
\boldsymbol v_a &= (2,4,6,3,3,(5,4)^{3a+1},2,2)
\end{aligned}` which improve the lower bound to $$`M(n)\geq\left\lfloor\frac{9n}{2}\right\rfloor-3\quad(n\geq2)` We conjecture that this lower bound is in fact exact.

:::div "cnj-upper-bound-m" +conjecture
*Conjecture 43* ().  

For every $`n\geq1`, the maximum meld count $`M(n)` of a minimal full-sided $`(n,m)`-wait is given by $$`M(1)=2,\qquad
M(n)=\left\lfloor\frac{9n}{2}\right\rfloor-3\quad(n\geq2)`
:::

# AI Disclosure
%%%
tag := "ai-disclosure"
number := false
%%%

During the preparation of this paper, the authors used OpenAI’s GPT 5.6 Sol, GPT 6 Astra, and Google’s Gemini 4 Argon to assist with manuscript drafting and editing, proving auxiliary lemmas, drafting candidate Lean 4 formalizations, and exploring possible research directions. The authors steered the process, independently verified all mathematical arguments, and made all decisions concerning the selection, significance, organization, and presentation of the results. The authors fully understand the paper and take full responsibility for the content.

::::div "refs" +references +«csl-bib-body» +«hanging-indent»
:::div "ref-ema_riichi_rules" +«csl-entry»
Association, European Mahjong. 2025. _Riichi Rules_. [http://mahjong-europe.org/portal/images/docs/Riichi-rules-2025-EN.pdf](http://mahjong-europe.org/portal/images/docs/Riichi-rules-2025-EN.pdf).
:::

:::div "ref-cheng_mathematical_2019" +«csl-entry»
Cheng, Yuan, Chi-Kwong Li, and Sharon H. Li. 2019. _Mathematical Aspect of the Combinatorial Game "Mahjong"_. arXiv:1707.07345. arXiv. [https://doi.org/10.48550/arXiv.1707.07345](https://doi.org/10.48550/arXiv.1707.07345).
:::

:::div "ref-atcoder_arc160d_2023" +«csl-entry»
{span +nocase}[evima]. 2023. _Editorial for AtCoder Regular Contest 160, Problem D: Mahjong_. [https://atcoder.jp/contests/arc160/editorial/6385](https://atcoder.jp/contests/arc160/editorial/6385).
:::

:::div "ref-goldenrain_zhihu_2026" +«csl-entry»
Goldenrain. 2026. _如何证明九莲宝灯是麻将中唯一的清一色九面听？ - Goldenrain的回答_. [https://www.zhihu.com/question/1907891078742401613/answer/1994212078718828650](https://www.zhihu.com/question/1907891078742401613/answer/1994212078718828650).
:::

:::div "ref-li_lets_2019" +«csl-entry»
Li, Sanjiang, and Xueqing Yan. 2019. _Let’s Play Mahjong!_ arXiv:1903.03294. arXiv. [https://doi.org/10.48550/arXiv.1903.03294](https://doi.org/10.48550/arXiv.1903.03294).
:::

:::div "ref-stephenson_wait_2022" +«csl-entry»
Stephenson, Alec. 2022. “Wait Patterns for Every Mahjong Ready Hand.” In _Proceedings of the 16th Australasian Conference on Mathematics and Computers in Sport_, edited by Ray Stefani and Adrian Schembri. ANZIAM Mathsport. [https://mathsportinternational.com/anziam/Mathsport%2016.pdf](https://mathsportinternational.com/anziam/Mathsport%2016.pdf).
:::

:::div "ref-wang_new_2022" +«csl-entry»
Wang, Qichao, Yang Zhou, Dongyi Zhu, and Yongming Li. 2022. “A New Approach to Compute Deficiency Number of Mahjong Configurations.” _Entertainment Computing_ 43 (August): 100509. [https://doi.org/10.1016/j.entcom.2022.100509](https://doi.org/10.1016/j.entcom.2022.100509).
:::

:::div "ref-yan_fast_2024" +«csl-entry»
Yan, Xueqing, Yongming Li, and Sanjiang Li. 2024. “A Fast Algorithm for Computing the Deficiency Number of a Mahjong Hand.” _Chinese Journal of Electronics_ 33 (6): 1383–98. [https://doi.org/10.23919/cje.2022.00.259](https://doi.org/10.23919/cje.2022.00.259).
:::

:::div "ref-geng_amusement_2010" +«csl-entry»
耿济. 2010. “数学娱乐（七）——一个麻将和牌问题.” 海南大学学报（自然科学版） 28 (2): 93–98. [https://doi.org/10.15886/j.cnki.hdxbzkb.2010.02.001](https://doi.org/10.15886/j.cnki.hdxbzkb.2010.02.001).
:::
::::

[^1]: GitHub repository: {span +uri}[[https://github.com/sun123zxy/ninegates-lean4](https://github.com/sun123zxy/ninegates-lean4)]

[^2]: {span +uri}[[https://sun123zxy.github.io/ninegates-viz/](https://sun123zxy.github.io/ninegates-viz/)]
