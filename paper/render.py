# /// script
# requires-python = ">=3.10"
# dependencies = ["reportlab==4.4.9"]
# ///
"""Draw monochrome paths in PDF and typeset every label in the paper's math font."""
from argparse import ArgumentParser
from math import exp, isclose, sqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output" / "pdf"
WIDTH, HEIGHT = 448, 169


class Figure:
    def __init__(self, path):
        self.path = path
        self.pdf = Canvas(str(path), pagesize=(WIDTH, HEIGHT), invariant=True)
        self.pdf.setTitle(path.stem)
        self.labels = []

    def label(self, x, y, tex, anchor=""):
        self.labels.append(
            rf"\put({x:.2f},{y:.2f}){{\makebox(0,0)[{anchor}]{{\small ${tex}$}}}}%"
        )

    def line(self, points, width=0.55, gray=0, dash=()):
        cv = self.pdf
        cv.setLineWidth(width)
        cv.setStrokeGray(gray)
        cv.setDash(dash)
        path = cv.beginPath()
        for i, (x, y) in enumerate(points):
            (path.lineTo if i else path.moveTo)(x, y)
        cv.drawPath(path)

    def marker(self, x, y, filled=True):
        cv = self.pdf
        cv.setDash([])
        cv.setLineWidth(0.85)
        cv.setFillGray(0 if filled else 1)
        cv.setStrokeGray(0)
        cv.circle(x, y, 2.45, fill=1, stroke=1)

    def finish(self, name):
        self.pdf.showPage()
        self.pdf.save()
        # The PDF contains paths only. TeX inserts vector glyphs at exact bp positions.
        return "\n".join([
            rf"\newcommand{{\{name}}}{{%",
            r"\begingroup\setlength{\unitlength}{1bp}%",
            r"\resizebox{\linewidth}{!}{%",
            rf"\begin{{picture}}({WIDTH},{HEIGHT})%",
            rf"\put(0,0){{\includegraphics[width={WIDTH}bp]{{{self.path.name}}}}}%",
            *self.labels, r"\end{picture}}\endgroup}", ""
        ])


class Axes:
    def __init__(self, fig, index, xrange, yrange, xticks, yticks, xlabel, ylabel):
        self.fig = fig
        self.x0, self.x1 = xrange
        self.y0, self.y1 = yrange
        self.left = (24, 261)[index]
        self.right = self.left + 181
        self.bottom, self.top = 31, 148
        l, r, b, t = self.left, self.right, self.bottom, self.top
        fig.line([(l,b),(r,b),(r,t),(l,t),(l,b)])
        for tick in xticks:
            x = self.x(tick)
            fig.line([(x,b),(x,b+3.3)])
            fig.line([(x,t),(x,t-3.3)])
            fig.label(x,b-9,str(tick))
        for tick in yticks:
            y = self.y(tick)
            fig.line([(l,y),(l+3.3,y)])
            fig.line([(r,y),(r-3.3,y)])
            fig.label(l-4.8,y,str(tick),"r")
        fig.label((l+r)/2,7,xlabel)
        fig.label(l,160,rf"\mathrm{{({('a','b')[index]})}}\quad {ylabel}","l")

    def x(self, t):
        return self.left+(t-self.x0)*(self.right-self.left)/(self.x1-self.x0)

    def y(self, t):
        return self.bottom+(t-self.y0)*(self.top-self.bottom)/(self.y1-self.y0)

    def curve(self, points, **style):
        self.fig.line([(self.x(x), self.y(y)) for x,y in points], **style)

    def guide(self, x):
        self.curve([(x,self.y0),(x,self.y1)],width=0.55,gray=0.45,dash=(1.5,2.4))

    def marker(self, x, y, filled=True):
        self.fig.marker(self.x(x),self.y(y),filled)

    def label(self, x, y, tex):
        self.fig.label(self.x(x),self.y(y),tex)


def shell_value(r):
    """H and d(log H)/dr for b = 4, R = 27 and d = 6."""
    if r <= 27:
        return 5., 0.
    if r >= 33:
        return 1., 0.
    x = (33-r)/6
    p, q = exp(-1/x), exp(-1/(1-x))
    h = 1+4*p/(p+q)
    slope = -4/6*p*q/(p+q)**2 * (1/x**2 + 1/(1-x)**2)
    return h, slope/h


def shell_figure(folder):
    fig = Figure(folder/"profile.pdf")
    for j, (yr, ticks, symbol) in enumerate([
        ((0,6),[0,1,3,5],r"H(r)"),
        ((-0.72,0.10),[-0.6,-0.4,-0.2,0],r"8\pi r(\rho+p_r)/F")
    ]):
        ax = Axes(fig,j,(9,39),yr,[9,15,21,27,33,39],ticks,r"r",symbol)
        for radius in (15,27,33):
            ax.guide(radius)
        # Sample only the changing interval and retain exact plateau endpoints.
        radii = [9]+[27+i/100 for i in range(601)]+[39]
        ax.curve(((r,shell_value(r)[j]) for r in radii),width=1.15)
        ax.marker(15,shell_value(15)[j])
    return fig.finish("shellplot")


def comparison_figure(folder):
    fig = Figure(folder/"comparison.pdf")
    a = Axes(fig,0,(0,7),(0,6),range(8),range(7),
             r"L_{\mathrm{ph}}/(2\pi M)",r"T_{\min}/(2\pi M)")
    # Both observables are in units of 2πM. Slanted lines have fixed T/L.
    a.curve([(0,0),(6,6)],width=0.65,gray=0.35,dash=(4,2.4))
    a.curve([(0,0),(6,3*sqrt(3))],width=0.65,gray=0.30,dash=(1,2))
    t = 3*sqrt(3)
    x = 15/7
    a.curve([(3,t),(7,t)],width=1.1)
    a.curve([(x,0),(x,x*sqrt(15/4))],width=1.1)
    for X,Y in [(3,t),(x,x*sqrt(15/4)),(x,0)]:
        a.marker(X,Y,False)
    for X,Y in [(6,t),(x,x*sqrt(3)/2)]:
        a.marker(X,Y)
    a.label(3.55,5.57,r"\mathcal C")
    a.label(1.76,3.54,r"\mathcal S")
    b = Axes(fig,1,(2,6),(3.8,8),[2,3,4,5,6],[4,5,6,7,8],
             r"s/M",r"R_{\mathrm{ar}}(s)/M")
    b.guide(3)
    for ell, dash in [(2,(4,2)), (3,())]:
        b.curve(((s,s+ell**2/s) for s in (2+i/100 for i in range(401))),
                width=1.05,dash=dash)
        b.marker(3,3+ell**2/3,ell==3)
    b.label(3.89,6.70,r"\ell/M=3")
    b.label(4.9,4.76,r"\ell/M=2")
    return fig.finish("comparisonplot")


def draw(folder):
    if not (shell_value(27)==(5,0) and shell_value(33)==(1,0)
            and isclose(shell_value(30)[1],-4/9)):
        raise ValueError("Check the shell profile and normalization")
    (folder/"figures.tex").write_text(shell_figure(folder)+comparison_figure(folder))


def compile_tex(folder, stem, cached):
    opts = ["--only-cached"] if cached else []
    subprocess.run(["tectonic", *opts, "--keep-logs", stem+".tex"], cwd=folder, check=True)
    lines = (folder/(stem+".log")).read_text(errors="replace").splitlines()
    errors = [line for line in lines if any(s in line for s in
              ("Overfull", "undefined references", "Missing character", "multiply defined"))]
    if errors:
        raise RuntimeError(errors)
    shutil.copyfile(folder/(stem+".pdf"),OUT/(stem+".pdf"))


def main():
    parser = ArgumentParser()
    parser.add_argument("--offline", action="store_true", help="use only cached TeX packages")
    parser.add_argument("--sources", type=Path, help="export the English manuscript sources")
    args = parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(prefix="photon-ring-") as temp:
        folder = Path(temp)
        draw(folder)
        for stem in ("photon-ring","comparison-en","comparison-fr"):
            shutil.copyfile(HERE/(stem+".tex"),folder/(stem+".tex"))
            compile_tex(folder,stem,args.offline)
        if args.sources:
            args.sources.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(folder/"photon-ring.tex",args.sources/"main.tex")
            for name in ("figures.tex","profile.pdf","comparison.pdf"):
                shutil.copyfile(folder/name,args.sources/name)


if __name__ == "__main__":
    main()
