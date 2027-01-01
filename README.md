# Exact prefix for sparse decimal cubes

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Cubes with at most three distinct decimal digits and a nonzero last digit

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A385/A385175.seq

Paper 6b369f46a963632cc7b95651 / 3 / root

SHA-256: d99c3452ab897d56bb082bfe284c4b035605988f7b14f42c5bb0c17e87dffae0

Gonzalo Martínez, OEIS A385175, revision twenty two, lines two through five, the complete printed list, with program limits on lines ten and eleven and extensions on lines sixteen and seventeen.

1,8,27,64,125,216,343,512,729,1331,2744,3375,46656,238328,778688,
1030301,5177717,7077888,9393931,700227072,1003003001,44474744007,
1000300030001,1000030000300001,1331399339931331,3163316636166336,1000003000003000001,1000000300000030000001,1000000030000000300000001
Cubes using at most three distinct digits, not ending in 0.
Select[Range[10^6]^3,Length[Union[IntegerDigits[#]]]<4&&IntegerDigits[#][[-1]]!=0&] (* _James C. McMahon_, Jun 30 2025 *)
fQ[n_] := Mod[n, 10] > 0 && Length@ Union@ IntegerDigits[n^3] < 4; k = 1; lst = {}; While[k < 1000002, If[ fQ@k, AppendTo[lst, k]]; k++]; lst^3 (* _Robert G. Wilson v_, Jul 10 2025 *)
a(28) from _Robert G. Wilson v_, Jul 10 2025
a(29) from _David A. Corneth_, Jul 10 2025
