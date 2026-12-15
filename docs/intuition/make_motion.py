"""Compare the dimension bounds of Theorems 1.3 and 1.6 along m = 2r.

Run python make_motion.py with Pillow installed. Output goes beside this file.
"""
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

BG = "#0B192B"
WHITE = "#FFF3DF"
MUTED = "#A6BED2"
TEAL = "#51E0C0"
GOLD = "#FFC563"
CORAL = "#FF8676"
LINE = "#29465F"
PANEL = "#11273C"
S = 2


@lru_cache(None)
def font(size, bold):
    names = ("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else (
        "segoeui.ttf", "DejaVuSans.ttf")
    for name in names:
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    raise OSError("Please install Segoe UI or DejaVu Sans.")


def mix(a, b, t):
    def channel(i):
        x, y = int(a[i:i+2], 16), int(b[i:i+2], 16)
        return round(x + t * (y - x))
    return tuple(channel(i) for i in (1, 3, 5))


def scaled(*args):
    return tuple(round(x * S) for x in args)


class Frame:
    def __init__(self):
        self.art = Image.new("RGB", scaled(840, 420), BG)
        self.draw = ImageDraw.Draw(self.art)

    def text(self, x, y, msg, size=18, color=WHITE, bold=False, align="m"):
        self.draw.text(scaled(x, y), msg, fill=color, font=font(size, bold),
                       anchor=align + "m")

    def box(self, x, y, w, h, color, radius=6):
        self.draw.rounded_rectangle(scaled(x, y, x + w, y + h),
                                    radius=round(radius * S), fill=color)

    def image(self):
        return self.art.resize((840, 420), Image.Resampling.LANCZOS)


def save(frames, duration):
    # A common palette keeps static text steady across frames.
    colors = [mix(BG, c, k / 31) for c in
              (WHITE, MUTED, TEAL, GOLD, CORAL, LINE, PANEL, "#5990B3")
              for k in range(32)]
    pal = Image.new("P", (1, 1))
    pal.putpalette([v for color in colors for v in color])
    images = [f.image().quantize(palette=pal, dither=Image.Dither.NONE)
              for f in frames]
    images[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=images[1:], loop=0, duration=duration,
                   optimize=False, disposal=1)


def lower_bound(m, r, lengths):
    """Use the column capacities of the selected truncation."""
    assert sum(lengths) == m + r and max(lengths) <= m
    return m * r - sum(min(r, u) for t in lengths for u in range(t))


def draw_grid(f, center, dim, r, phase):
    m = 2 * r
    two = dim == 2
    tint = TEAL if two else GOLD
    lengths = [m, r] if two else [r, r, r]
    bits = lower_bound(m, r, lengths)
    assert bits == (min(m, r) if two else r * (r + 3) // 2)
    f.box(center - 192, 93, 384, 264, PANEL, 16)
    f.text(center, 118, "Two dimensions" if two else "Three dimensions",
           21, WHITE, True)
    f.text(center, 144, "Identity + reversal" if two else "Every generator triple",
           16, MUTED)

    # Tile the mr bits in r rows. Each row has a diagonal
    # marker in 2D and 2, 3, ..., r+1 markers in the 3D lower bound.
    # This is a count diagram, not a representation of matrix entries.
    total = 0
    for i in range(r):
        for j in range(m):
            bright = j == 2 * i if two else j <= i + 1
            total += bright
            x = center + 15 * (j - r + 1.5 - phase)
            y = 233 + 15 * ((r - 2 + phase) / 2 - i)
            outer = i == r - 1 or j >= m - 2
            size = 12 * (0.25 + 0.75 * phase if outer else 1)
            c = tint if bright else LINE
            if outer:
                c = mix(PANEL, c, phase)
            f.box(x - size / 2, y - size / 2, size, size, c, size * 0.22)
    assert total == bits
    msg = ("Exactly " if two else "At least ") + str(bits)
    f.text(center, 331, msg + (" bit" if bits == 1 else " bits"), 23, tint, True)


def frames():
    for r, steps in [(8, [8]), (9, range(1, 9)), (10, range(1, 9))] + [
            (r, range(8, 0, -1)) for r in range(10, 2, -1)] + [
            (r, range(1, 9)) for r in range(3, 9)]:
        for k in steps:
            f = Frame()
            f.text(30, 34, "How many bits does scrambling lose?", 27, WHITE, True, "l")
            f.text(31, 67, "Joint survival of r independent Walsh frequencies",
                   18, MUTED, False, "l")
            f.box(628, 20, 183, 54, PANEL, 12)
            f.text(720, 46, f"r = {r}    m = {2*r}", 19, WHITE, True)
            t = min(1, k / 7)
            for dim, center in ((2, 220), (3, 620)):
                draw_grid(f, center, dim, r, t * (2 - t))
            f.box(37, 382, 14, 14, TEAL, 3)
            f.box(55, 382, 14, 14, GOLD, 3)
            f.text(81, 388, "Each bright bit doubles the survival probability.",
                   18, WHITE, False, "l")
            f.text(807, 388, f"{2*r*r} bits in each grid", 17, MUTED, False, "r")
            yield f


if __name__ == "__main__":
    delays = [65] * 129
    delays[0] = 1350
    delays[16] = 1100
    save(frames(), delays)
