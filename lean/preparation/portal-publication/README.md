# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s existence question for sequences with residues in the lower half modulo prime squares

## Original statement

    Does there exist an infinite strictly increasing sequence of positive integers $1\le a_1<a_2<\cdots$ such that, for every $i\ge1$ and every prime $p$, the least nonnegative residue $r$ of $a_i$ modulo $p^2$ satisfies $1\le r<p^2/2$?

## Source or original work

    Paul Erdős, Some problems and results on additive and multiplicative number theory (1981), end of printed p. 179 and opening of p. 180.

## Definitions and assumptions

    The least nonnegative residue is the unique integer $r$ with $0\le r<p^2$ and $a_i\equiv r\pmod{p^2}$. The lower bound excludes zero, and the upper bound is strict. Equivalently the upper bound is $2r<p^2$.

## Source attribution

Authors: Paul Erdős

Location: End of printed p. 179 and opening paragraph of p. 180 (PDF pages 9–10). The question begins “Is there a sequence of integers” and continues with the lower-half residue test.

Erdős proposed the residue condition and observed that it implies squarefreeness of all pairwise sums. The fixed Erdős Problems entry records the prime-interval obstruction. Wouter van Doorn and Terence Tao give the prime number theorem argument in v1 Remark 9 and v2 Remark 7, crediting that entry.

Previous manuscript commit: `eaf6198b3297ad7ec42ca1634f78914f1a19d634`

## 中文题名

厄尔德什关于素数平方模下半区余数序列的存在性问题

## 中文题面

是否存在无穷严格递增的正整数序列 $1\le a_1<a_2<\cdots$，使得对每个 $i\ge1$ 和每个素数 $p$，$a_i$ 模 $p^2$ 的最小非负余数 $r$ 都满足 $1\le r<p^2/2$？

## 中文假设

最小非负余数是唯一满足 $0\le r<p^2$ 且 $a_i\equiv r\pmod{p^2}$ 的整数 $r$。下界排除零，且上界为严格不等式，等价于 $2r<p^2$。

## 中文来源说明

保罗·厄尔德什，《加法与乘法数论中的若干问题与结果》（1981），印刷第 179 页末至第 180 页首。

## Mathematical value

The residue condition would give a single way to avoid each prime square in all pairwise sums. Formalizing its existence question captures how the location of sufficiently large primes obstructs this simultaneous residue condition.

## 中文价值说明

该余数条件若成立，就能用同一个办法保证所有二元和避开每个素数的平方。形式化这一存在性问题可以精确表达充分大的素数的分布如何排除该余数条件。
