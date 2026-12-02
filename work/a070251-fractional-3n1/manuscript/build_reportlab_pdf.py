"""Render the independently reviewed Markdown with locally available tools.

Mathematics is rendered from the unchanged TeX expressions at 600 dpi.
Only TeX aliases unsupported by MathText are normalized for presentation.
"""
from pathlib import Path
from html import escape
import hashlib
import json
import re
import subprocess

import matplotlib
matplotlib.use('Agg')
matplotlib.rcParams['mathtext.fontset'] = 'dejavuserif'
from matplotlib import font_manager
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser, math_to_image
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER, TA_JUSTIFY, TA_LEFT
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import (
    SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, Image, KeepTogether,
)
from pypdf import PdfReader

ROOT = Path('/workspace/scratch/ca05acc1e66c')
SOURCE = ROOT / 'a070251-research/manuscript/mathematical-note.md'
WORK = ROOT / 'tmp/pdfs/a070251-paper'
MATH = WORK / 'math'
OUTPUT = ROOT / 'output/pdf/A070251-complete-proofs.pdf'
PAGE_WIDTH, PAGE_HEIGHT = 612, 792
TEXT_WIDTH = 468
FONT_SIZE = 10.5
parser = MathTextParser('path')
math_manifest = {}


def setup_fonts():
    root = Path(font_manager.findfont('DejaVu Serif')).parent
    for name, filename in [
        ('Body', 'DejaVuSerif.ttf'), ('Body-Bold', 'DejaVuSerif-Bold.ttf'),
        ('Body-Italic', 'DejaVuSerif-Italic.ttf'),
        ('Body-BoldItalic', 'DejaVuSerif-BoldItalic.ttf'),
        ('Mono', 'DejaVuSansMono.ttf'), ('Sans', 'DejaVuSans.ttf'),
    ]:
        pdfmetrics.registerFont(TTFont(name, str(root / filename)))
    pdfmetrics.registerFontFamily('Body', normal='Body', bold='Body-Bold',
                                  italic='Body-Italic', boldItalic='Body-BoldItalic')


def normalized_math(expr):
    expr = re.sub(r'\s+', ' ', expr).strip()
    expr = re.sub(r'\\le(?![A-Za-z])', r'\\leq', expr)
    expr = re.sub(r'\\ge(?![A-Za-z])', r'\\geq', expr)
    return expr.replace(r'\square', '\u25a1')


def math_image(expr, size=FONT_SIZE):
    normalized = normalized_math(expr)
    key = hashlib.sha256((str(size) + ':' + normalized).encode()).hexdigest()[:20]
    if key not in math_manifest:
        prop = FontProperties(family='DejaVu Serif', size=size)
        tex = '$' + normalized + '$'
        width, height, depth, _, _ = parser.parse(tex, dpi=72, prop=prop)
        path = MATH / (key + '.png')
        math_to_image(tex, str(path), prop=prop, dpi=600, format='png', color='#111827')
        math_manifest[key] = dict(original=expr, rendered=normalized, path=str(path),
                                  width=float(width), height=float(height), depth=float(depth))
    return math_manifest[key]


def inline(nodes):
    parts = []
    for node in nodes:
        kind, val = node['t'], node.get('c')
        if kind == 'Str':
            parts.append(escape(val))
        elif kind in ('Space', 'SoftBreak'):
            parts.append(' ')
        elif kind == 'LineBreak':
            parts.append('<br/>')
        elif kind == 'Strong':
            parts.append('<b>' + inline(val) + '</b>')
        elif kind == 'Emph':
            parts.append('<i>' + inline(val) + '</i>')
        elif kind == 'Code':
            parts.append('<font name="Mono" size="8.1">' + escape(val[1]) + '</font>')
        elif kind == 'Math':
            m = math_image(val[1])
            parts.append(f'<img src="{m["path"]}" width="{m["width"]:.3f}" '
                         f'height="{m["height"]:.3f}" valign="{-m["depth"]:.3f}"/>')
        elif kind == 'Link':
            parts.append('<a href="' + escape(val[2][0], quote=True) +
                         '" color="#174B72">' + inline(val[1]) + '</a>')
        elif kind == 'Quoted':
            parts.append('\u201c' + inline(val[1]) + '\u201d')
        else:
            raise ValueError('Unhandled inline: ' + kind)
    return ''.join(parts)


def footer(canvas, doc):
    canvas.saveState()
    canvas.setStrokeColor(colors.HexColor('#CED6DE'))
    canvas.setLineWidth(.4)
    canvas.line(72, 47, 540, 47)
    canvas.setFont('Sans', 7.5)
    canvas.setFillColor(colors.HexColor('#566270'))
    canvas.drawString(72, 34, 'A070251  |  Complete positive proofs  |  Project review manuscript')
    canvas.drawRightString(540, 34, str(doc.page))
    canvas.restoreState()


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    MATH.mkdir(parents=True, exist_ok=True)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    setup_fonts()
    ast = json.loads(subprocess.run([
        'pandoc', str(SOURCE), '-f', 'markdown+tex_math_dollars-citations', '-t', 'json'
    ], check=True, capture_output=True, text=True).stdout)
    base = ParagraphStyle('Body', fontName='Body', fontSize=FONT_SIZE,
                          leading=15, spaceAfter=8, alignment=TA_JUSTIFY,
                          textColor=colors.HexColor('#111827'), autoLeading='max',
                          allowWidows=0, allowOrphans=0, splitLongWords=0)
    styles = {
        'body': base,
        'title': ParagraphStyle('Title', parent=base, fontName='Body-Bold', fontSize=21,
                                leading=27, spaceAfter=13, alignment=TA_LEFT),
        'heading': ParagraphStyle('Heading', parent=base, fontName='Body-Bold', fontSize=13,
                                  leading=18, spaceBefore=13, spaceAfter=8, keepWithNext=True,
                                  alignment=TA_LEFT),
        'meta': ParagraphStyle('Meta', parent=base, fontName='Sans', fontSize=9,
                               leading=13, spaceAfter=5, alignment=TA_LEFT,
                               textColor=colors.HexColor('#526173')),
        'cell': ParagraphStyle('Cell', parent=base, fontSize=10, leading=14,
                               spaceAfter=0, alignment=TA_LEFT),
        'bullet': ParagraphStyle('Bullet', parent=base, fontSize=9.4, leading=14,
                                 leftIndent=9, firstLineIndent=-9, spaceAfter=4,
                                 alignment=TA_LEFT),
        'statement': ParagraphStyle('Statement', parent=base, keepWithNext=True),
    }
    story = []
    for index, block in enumerate(ast['blocks']):
        kind, val = block['t'], block.get('c')
        if kind == 'Header':
            if val[0] == 1:
                story.append(Paragraph(inline(val[2]), styles['title']))
                story.append(Paragraph('@tharunekam, assisted by ChatGPT', styles['meta']))
                story.append(Paragraph('December 2, 2026', styles['meta']))
                story.append(Spacer(1, 9))
            else:
                story.append(Paragraph(inline(val[2]), styles['heading']))
        elif kind in ('Para', 'Plain'):
            if len(val) == 1 and val[0]['t'] == 'Math' and val[0]['c'][0]['t'] == 'DisplayMath':
                expr = val[0]['c'][1]
                m = math_image(expr, 11.3)
                expressions = re.split(r'\\qquad\s*', expr) if m['width'] > TEXT_WIDTH else [expr]
                lines = []
                for expr in expressions:
                    m = math_image(expr, 11.3)
                    if m['width'] > TEXT_WIDTH:
                        raise ValueError('Display mathematics is wider than the page')
                    pic = Image(m['path'], width=m['width'], height=m['height'])
                    pic.hAlign = 'CENTER'
                    lines.extend([pic, Spacer(1, 5)])
                story.append(KeepTogether([Spacer(1, 3)] + lines + [Spacer(1, 4)]))
            else:
                rendered = inline(val)
                style = styles['statement'] if re.match(r'<b>(Lemma|Theorem) ', rendered) else styles['body']
                story.append(Paragraph(rendered, style))
        elif kind == 'BulletList':
            for item in val:
                if len(item) != 1 or item[0]['t'] not in ('Plain', 'Para'):
                    raise ValueError('Unexpected nested list')
                story.append(Paragraph('\u2022 ' + inline(item[0]['c']), styles['bullet']))
            story.append(Spacer(1, 4))
        elif kind == 'Table':
            rows = val[3][1] + [row for body in val[4] for row in body[3]]
            data = []
            for row in rows:
                data.append([Paragraph(' '.join(inline(b['c']) for b in cell[4]), styles['cell'])
                             for cell in row[1]])
            table = Table(data, colWidths=[50, 270, 105], hAlign='CENTER', repeatRows=1)
            table.setStyle(TableStyle([
                ('LINEABOVE', (0, 0), (-1, 0), .7, colors.HexColor('#4A5568')),
                ('LINEBELOW', (0, 0), (-1, 0), .5, colors.HexColor('#4A5568')),
                ('LINEBELOW', (0, -1), (-1, -1), .7, colors.HexColor('#4A5568')),
                ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#EEF2F6')),
                ('ROWBACKGROUNDS', (0, 1), (-1, -1), [colors.white, colors.HexColor('#FAFBFC')]),
                ('VALIGN', (0, 0), (-1, -1), 'MIDDLE'),
                ('TOPPADDING', (0, 0), (-1, -1), 5),
                ('BOTTOMPADDING', (0, 0), (-1, -1), 5),
                ('LEFTPADDING', (0, 0), (-1, -1), 10),
            ]))
            story.extend([table, Spacer(1, 10)])
        else:
            raise ValueError('Unhandled block: ' + kind)
    doc = SimpleDocTemplate(str(OUTPUT), pagesize=(PAGE_WIDTH, PAGE_HEIGHT),
                            leftMargin=72, rightMargin=72, topMargin=58, bottomMargin=62,
                            title='Four divisibility properties of the unrelated-factorial numbers',
                            author='tharunekam, assisted by ChatGPT',
                            subject='Complete elementary proofs and Lean verification of four A070251 conjecture groups')
    doc.build(story, onFirstPage=footer, onLaterPages=footer)
    pdf = PdfReader(str(OUTPUT))
    text = '\n\n'.join(page.extract_text() for page in pdf.pages)
    (WORK / 'extracted-text.txt').write_text(text)
    subprocess.run(['pdftoppm', '-r', '115', '-png', str(OUTPUT), str(WORK / 'page')],
                   check=True, capture_output=True)
    receipt = dict(source=str(SOURCE), source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                   pdf=str(OUTPUT), pdf_sha256=hashlib.sha256(OUTPUT.read_bytes()).hexdigest(),
                   bytes=OUTPUT.stat().st_size, pages=len(pdf.pages),
                   renderer='ReportLab with MathText 600-dpi formula images',
                   unique_math_images=len(math_manifest), visual_review_complete=False)
    (WORK / 'math-manifest.json').write_text(json.dumps(math_manifest, indent=2))
    (WORK / 'build-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
