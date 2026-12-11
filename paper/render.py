# /// script
# requires-python = ">=3.10"
# dependencies = ["reportlab==4.4.9"]
# ///
"""Render the vector figure with ReportLab and typeset the note with Tectonic."""
from math import exp
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output" / "pdf"


def transition(x):
    if x <= 0:
        return 0.
    if x >= 1:
        return 1.
    a, b = exp(-1 / x), exp(-1 / (1 - x))
    return a / (a + b)


def profile(path):
    # Example R=27, d=6, b=4. The horizontal axis is linear in areal radius.
    canvas = Canvas(str(path), pagesize=(454, 131), invariant=1)
    canvas.setTitle("Example of a compact radial transition")
    ink, sea, rust = map(HexColor, ("#15283C", "#006B6A", "#974124"))
    muted, line, shade = map(HexColor, ("#4A5E71", "#BDC8CE", "#FCF0E7"))

    def x(r):
        return 29 + (r-9) * 13.6

    def y(h):
        return 26 + 13.5*h

    def label(a, b, text, color=muted, font="Helvetica", size=9):
        canvas.setFont(font, size)
        canvas.setFillColor(color)
        canvas.drawCentredString(a, b, text)

    canvas.setFillColor(shade)
    canvas.rect(x(27), 25, x(33)-x(27), 82, stroke=0, fill=1)
    canvas.setLineWidth(0.55)
    canvas.setStrokeColor(line)
    canvas.line(x(9), 25, x(39.8), 25)
    for h in (1, 5):
        canvas.line(x(9), y(h), x(39.8), y(h))
        label(16, y(h)-3, str(h))
    label(9, 109, "H", ink, "Times-Italic", 12)
    label(449, 10, "r", ink, "Times-Italic", 12)
    for r, desc in ((9, "Horizon"), (15, "Photon ring"), (27, ""), (33, "")):
        canvas.setStrokeColor(line if r != 15 else sea)
        canvas.setDash([2.5, 2])
        canvas.line(x(r), 25, x(r), 107)
        canvas.setDash([])
        label(x(r), 10, str(r), ink)
        if desc:
            label(x(r)+ (16 if r == 9 else 0), 115, desc, ink, "Helvetica-Bold")
    label(x(30), 115, "Exotic shell", rust, "Helvetica-Bold")
    label(x(36.5), 56, "H = 1", sea, "Helvetica-Bold")
    label(x(20.8), 74, "H = 5", sea, "Helvetica-Bold")
    canvas.setLineWidth(1.95)
    for lo, hi, color in [(9, 27, sea), (27, 33, rust), (33, 39.8, sea)]:
        curve = canvas.beginPath()
        for i in range(161):
            r = lo + (hi-lo)*i/160
            h = 1+4*transition((33-r)/6)
            (curve.moveTo if i == 0 else curve.lineTo)(x(r), y(h))
        canvas.setStrokeColor(color)
        canvas.drawPath(curve)
    canvas.setFillColor(sea)
    canvas.circle(x(15), y(5), 3.2, stroke=0, fill=1)
    canvas.showPage()
    canvas.save()


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="peng-paper-") as temp:
        temp = Path(temp)
        profile(temp / "profile.pdf")
        shutil.copyfile(HERE / "photon-ring.tex", temp / "photon-ring.tex")
        subprocess.run(["tectonic", "--keep-logs", "photon-ring.tex"], cwd=temp, check=True)
        log = (temp / "photon-ring.log").read_text(errors="replace")
        for msg in ("Overfull", "undefined references", "Missing character"):
            if msg in log:
                raise RuntimeError([line for line in log.splitlines() if msg in line])
        shutil.copyfile(temp / "photon-ring.pdf", OUT / "photon-ring.pdf")
