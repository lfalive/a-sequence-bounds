"""Rebuild note.pdf with Python 3 and reportlab 5.1.3, using standard PDF fonts."""
from pathlib import Path

from reportlab.lib.colors import HexColor as color
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

dest = Path(__file__).resolve().with_name("note.pdf")
c = Canvas(str(dest), pagesize=A4, invariant=1)
c.setAuthor("lfalive")
c.setTitle("A constructive lower bound for reciprocal sums of A-sequences")
c.setSubject("Private research note on the reciprocal-sum part of Erdos problem 876")
W,H = A4
left = 54
width = W-2*left
ink, mute, green, pale, rule = map(color, ["#152842","#455C70","#006955","#EAF5F1","#CCDAD9"])


def label(x,y,s,font='Helvetica',size=9,col=mute,align='left'):
    c.setFillColor(col)
    c.setFont(font,size)
    dict(left=c.drawString,right=c.drawRightString,center=c.drawCentredString)[align](x,y,s)


def line(y,col=rule):
    c.setStrokeColor(col)
    c.setLineWidth(.7)
    c.line(left,y,W-left,y)


def start(page,tag):
    global y
    label(left,H-42,"NUMBER THEORY    /    RESEARCH NOTE", "Helvetica-Bold",9,green)
    label(W-left,H-42,tag,"Helvetica",9,mute,"right")
    line(H-53)
    line(47)
    label(left,30,"lfalive    /    Private draft    /    17 December 2026")
    label(W-left,30,f"{page}   /   3","Helvetica-Bold",9,green,"right")
    y=H-71


def end():
    print("Space before footer (pt)",round(y-47))
    assert y>50
    c.showPage()


def p(text,sz=11.8,lead=15.8,gap=7,col=ink,font="Times-Roman",indent=0):
    global y
    block=Paragraph(text,ParagraphStyle("s",fontName=font,fontSize=sz,leading=lead,textColor=col))
    _,height=block.wrap(width-indent,900)
    block.drawOn(c,left+indent,y-height)
    y-=height+gap


def head(text):
    global y
    y-=5
    p(text,15,18,6,green,"Times-Bold")


def table(rows,cols):
    global y
    for i,row in enumerate(rows):
        if i==0 or i%2==0:
            c.setFillColor(pale if not i else color("#F3F7F8"))
            c.rect(left,y-22,width,22,fill=1,stroke=0)
        for j,(v,x) in enumerate(zip(row,cols)):
            size=9 if i==0 else 10.3
            font="Helvetica-Bold" if i==0 else "Helvetica"
            right=j==len(row)-1
            if not right:
                limit=cols[j+1]-x
                if j==len(row)-2:
                    limit-=c.stringWidth(row[-1],font,size)
                assert c.stringWidth(v,font,size)+6<limit,v
            label(left+x,y-15,v,font,size,green if not i else ink,"right" if right else "left")
        y-=22
    line(y)
    y-=11


def formula(s):
    global y
    sz=min(13,13*(width-18)/c.stringWidth(s,"Times-Italic",13))
    label(W/2,y-13,s,"Times-Italic",sz,ink,"center")
    y-=24


start(1,"01    /    Construction")
p("A constructive lower bound for<br/>reciprocal sums of A-sequences",27,29,10,ink,"Times-Bold")
p("lfalive    |    17 December 2026    |    Lean 4 formalization included",9.5,12,17,mute,"Helvetica")
p("<b>Abstract.</b> An A-sequence is a strictly increasing sequence of positive integers in which no term is a sum of distinct earlier terms. We give an infinite example with a convergent reciprocal sum exceeding 2.0661062616. The example uses three successive families of rows. Counting the few exceptional residues in the second family keeps its row spacing small. A finite integer certificate suffices for the strict inequality.")
head("1.   The bound")
p("Let <i>R</i> be the supremum of reciprocal sums of A-sequences. This is the reciprocal-sum question in Erdos problem 876 [1]. The separate question there about growth of gaps is outside the scope of this note.")
c.setFillColor(pale)
c.rect(left,y-46,width,46,fill=1,stroke=0)
label(left+13,y-18,"THEOREM","Helvetica-Bold",9,green)
label(left+13,y-34,"An infinite A-sequence exists with reciprocal sum s > 2.0661062616.","Times-Bold",13,ink)
y-=57
p("Abbott [2] used the seed 1, 2, 4, 8 and the parameter 24. We use the same starting data. Yang [3] stated the lower bound 2.065436491. We compare these numerical guarantees on page 3. The exact value of <i>R</i> remains undetermined by this argument.")
head("2.   An explicit infinite example")
p("Take the union <i>F</i> of the four families below. In each row, <i>i</i> runs through the integers from 1 through <i>m</i>, inclusive. The remaining indices run independently over 0 through 45 for <i>j</i> and 0 through 7 for <i>k</i>.")
table([["Family","Elements","m","Terms"],
       ["Seed","1, 2, 4, 8","-","4"],
       ["I","24i + 1","55","55"],
       ["II","52566i + 1081 + 24j","9","414"],
       ["III","140150272i + 369043 + 52566k + 24j","43","15,824"]],[10,75,374,width-10])
p("These families occupy disjoint intervals. Within each family the rows are disjoint and the offsets are distinct. There are 16,297 terms in <i>F</i>. Put <i>T</i> equal to one plus the sum of its elements.")
formula("T = 48,799,103,007,297.       Append T, 2T, 4T, 8T, ... to F in increasing order.")
p("Each appended term is exactly one more than the sum of all earlier terms. None can be a forbidden subset sum. Their reciprocals have sum 2/<i>T</i>, so the series converges. It remains to verify the finite prefix and the numerical bound.")
end()

start(2,"02    /    Proof of admissibility")
p("Why the rows work",23,27,9,ink,"Times-Bold")
p("Call a finite set admissible if its increasing enumeration has the A-sequence property. Let <i>E</i> be admissible with sum <i>S</i>. Call a nonempty set <i>L</i> of nonnegative integer offsets safe for <i>E</i> if no positive difference of two offsets is a subset sum of <i>E</i>.")
head("3.   Two row lemmas")
p("Take positive integers <i>D, b, m</i> with <i>z &lt; b</i> and <i>b + z &lt; D</i> for each <i>z</i> in a finite safe set <i>L</i>. Form all rows <i>Di + b + z</i> with <i>i</i> from 1 through <i>m</i>. For any selection of new terms, write its sum as <i>Dq + r</i>, where <i>q</i> is the sum of its row indices and <i>r</i> is the sum of its residues <i>b + z</i>, without reduction.")
p("<b>Lemma 1.</b> If <i>S + r &lt; D + b</i> for every selection with <i>q &lt; m</i>, adjoining all the rows preserves admissibility.")
p("<i>Proof.</i> The empty selection shows that every new term exceeds <i>S</i>. Consider a representation of a term from row <i>i</i> by distinct smaller terms. If <i>q &lt; i</i>, the total is less than <i>Di + b</i>. If <i>q &gt; i</i>, it exceeds the target. For <i>q = i</i> at least one new term is used, and two residues already sum to at least <i>2b</i>, more than the target residue. Exactly one smaller term from this row is used. The old terms would then realize a positive offset difference, a contradiction.")
p("<b>Lemma 2.</b> Let <i>K</i> be positive. If <i>S + r + b</i> is at most <i>D</i> whenever <i>q &lt; K</i>, then the offsets <i>Di + z</i>, with <i>i</i> from 0 through <i>K</i> and <i>z</i> in <i>L</i>, are safe for the enlarged set.")
p("<i>Proof.</i> A positive offset difference across <i>d</i> rows lies strictly between <i>Dd - b</i> and <i>Dd + b</i>. If <i>q &lt; d</i>, the available sum is at most <i>D(d - 1) + S + r</i>, hence at most <i>Dd - b</i>. If <i>q</i> is at least <i>d</i> and a new term is used, the sum is at least <i>Dd + b</i>. Only the case <i>q = d = 0</i> remains, excluded by safety of <i>L</i>.")
head("4.   Checking the parameters")
p("<b>I.</b> The seed consists of powers of two, has sum 15 and admits the safe set {0}. With <i>D = 24, b = 1</i>, the selection size equals <i>r</i>. The indices are distinct, so <i>10r</i> is at most <i>q + 45</i> by summing the deficits below 10. Thus <i>q &lt; 55</i> gives <i>r</i> at most 9 and <i>q &lt; 45</i> gives at most 8. Apply the two lemmas using 15 + 9 &lt; 25 and 15 + 8 + 1 = 24. This gives the 46 safe offsets <i>24j</i>.")
p("<b>II.</b> Now <i>S = 37030, D = 52566, b = 1081</i>. Every residue is at most 2161. Only the seven terms in row 1 with <i>j</i> from 39 to 45 exceed <i>1993i</i> in residue. Their total excess is 24(1 + ... + 7) = 672. Thus <i>r</i> is at most <i>1993q + 672</i>. For <i>q &lt; 9</i> this gives <i>S + r</i> at most 53646, one less than <i>D + b</i>. For <i>q &lt; 7</i> use 37030 + 6(2161) + 1081 = 51077 &lt; 52566. Lemma 2 yields the 368 offsets used in III.")
p("<b>III.</b> Here <i>S = 109519744, D = 140150272, b = 369043</i>. The maximum offset is 369042. For <i>q &lt; 43</i> at most 42 terms occur, so <i>S + r</i> is at most 109519744 + 42(738085) = 140519314 &lt; 140519315. Lemma 1 finishes the proof of admissibility.")
end()

start(3,"03    /    Certificate and sources")
p("An integer certificate for the bound",23,27,9,ink,"Times-Bold")
head("5.   Rounding down")
p("Put <i>M</i> = 10<super>14</super>. Give each term <i>x</i> weight equal to the integer quotient of <i>M</i> by <i>x</i>. Dividing this weight by <i>M</i> yields a lower bound on 1/<i>x</i>. In family III one may replace every term in each row by the largest term in that row, since weights decrease weakly as the denominator grows.")
table([["Terms","Calculation","Lower weight"],
       ["Seed and I","59 exact integer quotients","206,365,980,646,812"],
       ["II","414 exact integer quotients","243,505,557,934"],
       ["III","368 times the sum of 43 quotients","1,139,959,120"],
       ["Total","Tail omitted","206,610,626,163,866"]],[10,115,width-10])
p("The total exceeds 206,610,626,160,000. Dividing by <i>M</i> proves the strict inequality in the theorem. No estimate of the infinite tail is needed for this conclusion.")
head("6.   Verification")
p("The Lean file <i>ReciprocalBest.lean</i> verifies the construction and the bound. The main theorem is <i>ReciprocalBlocks.erdos_partial</i>. Its printed axiom dependencies are propext, Classical.choice and Quot.sound. The repository pins Lean 4.36.0 and Mathlib. Reproduction instructions are in the README.")
p("A separate integer calculation in <i>scripts/verify.py</i> enumerates reachable subset sums up to the 473rd term and checks all 682 distinct positive differences of the final offsets. It uses the last row bound from Section 4. For a numerical check it rounds down each finite reciprocal and the single tail sum 2/<i>T</i> at scale 10<super>32</super>. The 16,298 rounding errors together are strictly less than 16298 / 10<super>32</super>. The error is positive since 49 does not divide 10<super>32</super>.")
formula("2.06610626730174687757275688206374  <  s  <  2.06610626730174687757275688222672.")
head("7.   Scope of the comparison")
p("The difference between 2.0661062616 and the threshold 2.065436491 in Yang's abstract [3] is 0.0006697706. These are lower bounds. The comparison alone does not rank the exact sums of the examples. We could verify the abstract but could not check the complete construction in [3]. The search log in the repository records other sources consulted. Priority is open.")
head("References")
for ref in [
    "[1] T. F. Bloom (ed.). Erdos Problems, problem 876. www.erdosproblems.com/876.",
    "[2] H. L. Abbott. On sum-free sequences. <i>Acta Arithmetica</i> 48 (1987), 93-96, especially p. 96. DOI 10.4064/aa-48-1-93-96.",
    "[3] S. C. Yang. Note on the reciprocal sum of a sum-free sequence. <i>Journal of Mathematical Research and Exposition</i> 29 (2009), 753-755. DOI 10.3770/j.issn:1000-341X.2009.04.023. Publisher abstract.",
]:
    p(ref,10.6,12.7,4)
y-=6
p("Maintained by lfalive. OpenAI Codex assisted with the construction, code and writing. Private draft, without peer review.",9,11,0,mute,"Helvetica")
end()
c.save()
