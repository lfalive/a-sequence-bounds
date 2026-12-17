# Literature check and numerical comparison

Reviewed on 16–17 December 2026. We have checked the full text of Yang's 2009 paper, including its concluding question. The affirmative answer is a mathematical implication of our formal result. Priority remains an open bibliographic question.

## What Yang asked

S. C. Yang, [Note on the Reciprocal Sum of a Sum-Free Sequence](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1), *Journal of Mathematical Research and Exposition* 29 (4), July 2009, 753–755. DOI `10.3770/j.issn:1000-341X.2009.04.023`.

- The definition on p. 753 forbids a term from being the sum of distinct other terms. Positivity makes this equivalent to testing distinct smaller terms, the condition formalized here.
- The theorem starts on p. 753. Equation (6) on p. 754 gives a 150-term construction with reciprocal sum above 2.065436491. The word “upper” occurs in the paper, but the examples give lower bounds on the supremum.
- Section 3 on pp. 754–755 adds 46 terms and discusses an infinite extension. The final question on p. 755 asks for an A-sequence with reciprocal sum strictly greater than **2.0660**. Our `yang_question` proves exactly this existence statement. The source PDF is not redistributed.

## What was computed

Both constructions begin with 1, 2, 4, 8 and the 55 terms $24i+1$ for $1\le i\le55$. Yang then uses $38257+24j$ for $1\le j\le46$ and $75504+24k$ for $1\le k\le45$. The concluding remark appends $5304261+24r$ for $1\le r\le46$. Our construction diverges at term 60. It uses nine rows of 46 terms, then 43 rows of 368 terms, with the offsets and residue bounds in [the note](../paper.pdf).

[compare.py](compare.py) verifies admissibility of both printed prefixes by subset-sum enumeration and evaluates the following intervals. Each displayed value is rounded down with error less than $10^{-18}$.

| Construction | Terms | Reciprocal sum |
| --- | ---: | ---: |
| Yang, equation (6) | 150 | 2.065436491215958411 |
| Yang, concluding remark | 196 | 2.065445162567071020 |
| Concluding remark followed by every power of two from $2^{28}$ | infinite | 2.065445170017651617 |
| Compact witness before its last term | 325 | 2.065997149862595081 |
| Compact witness, spacing 46515 | 326 | 2.066000708138254696 |
| Higher sum, spacing 52566 | 427 | 2.065997961760749042 |
| Higher sum, spacing 52566 | 428 | 2.066000070686778462 |
| Our first two families plus seed | 473 | 2.066094862049812128 |
| Our full construction including tail | infinite | 2.066106267301746877 |

The 196 terms sum to 249267266, so the first power of two exceeding the total is $2^{28}$. All later powers together with this term add $2^{-27}$ to the reciprocal sum. This controls only that type of extension. The exact difference between the sum of our full sequence and Yang's **196-term finite sum** lies strictly between 0.00066110473467585690 and 0.00066110473467585691. For comparison, 0.0006697706 is merely the difference between our formal threshold and the decimal threshold in the abstract. It is not the improvement over the larger example.

## Prior work and search limits

- [Erdős problem 876](https://www.erdosproblems.com/876) asks for a supremum and also discusses growth of gaps. This work gives a lower bound only. It uses the A-sequence restriction on arbitrary finite sums of distinct terms.
- H. L. Abbott, [On sum-free sequences](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/48/1/105182/on-sum-free-sequences), *Acta Arith.* 48 (1987), 93–96. [Page 96](https://matwbn.icm.edu.pl/ksiazki/aa/aa48/aa4819.pdf#page=4) reports 2.0648 with the seed 1, 2, 4, 8 and parameter 24. [MathWorld](https://mathworld.wolfram.com/A-Sequence.html) gives an older 2.0649 reference. [Finch's addenda, §2.20](https://arxiv.org/pdf/2001.00578#page=25) point to Yang's improvement.
- We followed the [OpenAlex citations of Yang 2009](https://api.openalex.org/works?filter=cites%3AW2269415490&per_page=50). There were five indexed citing works including Finch. We also searched citations of [Chen](https://doi.org/10.1007/s11425-012-4540-6), and reviewed leads including [Wu, 2014](https://doi.org/10.1360/n012013-00102), [Yang, 2015](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf), and [On Levine–O'Sullivan's sequence and its conjecture, 2016](https://doi.org/10.1007/s10114-016-5650-9). Yang's 2015 paper proves an upper estimate of 2.8570 and cites the 2009 example as reference 9. For some other leads only the title, abstract or citation record was available.
- Searches in English and Chinese used titles, author names, “A-sequence”, “sum-free sequence”, “Erdős reciprocal sum”, “无和序列”, “无和数列”, “倒数和”, “下界” and the decimals 2.065436491, 2.06544516256707 and 2.0660. No earlier answer exceeding 2.0660 was identified in the sources checked. This is not an exhaustive survey of journals, theses, private communications or recent preprints. The repository makes no claim of a world record or first solution.
