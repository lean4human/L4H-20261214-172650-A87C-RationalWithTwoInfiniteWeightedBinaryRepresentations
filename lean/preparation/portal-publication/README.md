# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Graham question on two infinite weighted binary representations of a rational

## Original statement

    A representation of a rational number $x$ is an infinite strictly increasing sequence $a_1<a_2<\cdots$ of positive integers satisfying
    $$x=\sum_{k=1}^{\infty}\frac{a_k}{2^{a_k}}.$$
    Is there a rational number $x$ with at least two distinct representations?

## Source or original work

    Erdős and Graham, Old and New Problems and Results in Combinatorial Number Theory, 1980, printed page 63.

## Definitions and assumptions

    Count two representations as distinct when their sets of positive integer terms differ. Since $\sum_{j\ge 1} j/2^j=2$, each such series converges. The sum is required to equal the rational value $x$.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: 1980 monograph, printed page 63, first paragraph, final question. Erdős repeats the wording in 1988, printed page 104.

Tengely, Ulas and Zygadło proved the stronger finite lower bound of three in 2020. Zeraoulia Rafik exhibited a simple rational witness in 2026. Linmiao Xu supplied a verified Lean proof.

Previous manuscript commit: `e4b0231a9fc8a8e07a3a1ed71d99898fff042df1`

## 中文题名

Erdős–Graham 问题：有理数的两种加权二进制无穷级数表示

## 中文题面

有理数 $x$ 的一种表示是满足下式的严格递增正整数无穷序列 $a_1<a_2<\cdots$。
$$x=\sum_{k=1}^{\infty}\frac{a_k}{2^{a_k}}.$$
是否存在有理数 $x$，具有至少两种不同的表示？

## 中文假设

两种表示的正整数项集合不同时才算不同。由 $\sum_{j\ge 1} j/2^j=2$，这类级数都收敛。其和须等于有理数 $x$。

## 中文来源说明

Erdős 与 Graham，《组合数论中的新旧问题和结果》，1980 年，印刷第 63 页。

## Mathematical value

The target requires two distinct infinite supports with the same rational sum.

## 中文价值说明

目标要求两个不同的无穷项集合具有同一个有理数和。
