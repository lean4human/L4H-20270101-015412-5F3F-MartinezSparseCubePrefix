# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact prefix for sparse decimal cubes

## Original statement

    Select a cube $c=x^3$ of a positive integer $x$ if its usual decimal expansion contains at most three distinct digits and its last digit is nonzero. Zeros elsewhere are allowed.
    
    For $1\le x\le 100000001$, the complete list of selected cubes in strictly increasing order is
    
    $1$, $8$, $27$, $64$, $125$  
    $216$, $343$, $512$, $729$, $1331$  
    $2744$, $3375$, $46656$, $238328$, $778688$  
    $1030301$, $5177717$, $7077888$, $9393931$, $700227072$  
    $1003003001$, $44474744007$, $1000300030001$, $1000030000300001$, $1331399339931331$  
    $3163316636166336$, $1000003000003000001$, $1000000300000030000001$, $1000000030000000300000001$
    
    There are $29$ entries. The first $26$ are exactly those obtained for $x\le 1000000$, and the first $27$ are exactly those obtained for $x\le 1000001$.

## Source or original work

    Gonzalo Martínez, OEIS A385175, fixed revision 22, July 10, 2025

## Definitions and assumptions

    Use ordinary decimal digits without leading zeros and count different digits once.
