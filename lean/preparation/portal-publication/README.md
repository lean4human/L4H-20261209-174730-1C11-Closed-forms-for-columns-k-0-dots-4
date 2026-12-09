# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed forms for columns $k=0,\dots,4$

## Original statement

    With $T(n,k)=[x^{-k}]\sum_{j\in\mathbb Z}x^j(1-x^j)^{n+j}$ in $\mathbb Q((x))$: $T(n,0)=-1$ ($n\geq1$); $T(n,1)=1$ ($n\geq1$); $T(n,2)=-(n-2)$ ($n\geq2$); $T(n,3)=\frac{n(n-3)}2+2$ ($n\geq3$); $T(n,4)=-\frac{(n-3)(n^2-3n+8)}6$ ($n\geq4$).

## Source or original work

    Mathesis: oeis-a391810-alternating-jacobsthal, version 4.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885968-oeis-a391810-formula-5-comments-c-1-c-10-and-prime-index-vanishing/blob/c5962d414d5d6b9edd7fa895a7911f9b5e919041/versions/v4/manuscript/note.tex
    Statement location: quote_1: bytes 8289..8553 sha256 026756ca14d0e131e55048bceb5a4e66a2bdc2e16b9cbba7f1a95ada9ce0d71f
    Mathesis target: mathesis-papers/10.5281-zenodo.23885968-oeis-a391810-formula-5-comments-c-1-c-10-and-prime-index-vanishing/direct-3fac0a4717e91cbe079ef560
    Source SHA-256: dcd8d8ba15deb27922421f185bc43e55fe6d1973000a309b497377bb6c64d944
    Target SHA-256: d44d0e74b08610f02204896cc0d85b1eb551de99bbb5476268818bf8bdffd2d4
    Public package SHA-256: 988587e461e44caf5539b1f603c1028d13882fa783650791f8e291e0648db31f

## Definitions and assumptions

    definitions: $T(n,k)$ as in c1.
    
    domains: $n\in\mathbb N$; values in $\mathbb Q$.
    
    quantifiers: Five separate universal statements over $n$ in their ranges.
    
    assumptions: $n\ge1$, $n\ge1$, $n\ge2$, $n\ge3$, $n\ge4$ respectively.
    
    boundaries: Lower endpoints of the ranges included.
    
    nonvacuity: Each range is nonempty, e.g. $n=4$ for all five.
    
    prerequisites: Divisor formula (c3).
