"""Generate the explanatory SVG from the two checked witnesses."""

from twins import run


def render():
    data = run()
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="530" viewBox="0 0 1080 530"'
        ' role="img" aria-labelledby="title desc">',
        '<title id="title">A three-bit upgrade. Two old readings change versus one.</title>',
        '<desc id="desc">Each horizontal row is a clique. Left lengths 7, 7, 3, 3. '
        "Right lengths 7, 6, 5, 2. Each row with seven jobs forces at least one edit. "
        "The final column attains that bound.</desc>",
        '<rect width="1080" height="530" rx="20" fill="#111b23"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif" fill="#f9f5ea">',
    ]
    add = out.append
    gold, green, muted = "#ffcb73", "#84dfce", "#bfd2d8"

    def label(x, y, t, size, color=muted, weight=400, align="start"):
        add(
            f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" '
            f'text-anchor="{align}">{t}</text>'
        )

    label(38, 43, "THE PRICE OF FORGETTING    /    04 → 08 CODES", 17, gold, 700)
    label(1042, 43, "HIGGS AI", 17, gold, 700, "end")
    label(38, 91, "Same local counts. Different minimum repairs.", 36, "#ffffff", 700)
    label(38, 126, "Each row needs distinct patterns. Six fit without changing old answers.", 21)
    add('<path d="M38 149H1042 M540 167V442 M38 465H1042" stroke="#405462"/>')
    for side, start, title in [("left", 38, "A"), ("right", 575, "B")]:
        ex = data[side]
        price = ex["wider"]["8"]
        columns = price["new_columns"]
        label(
            start,
            195,
            f"{title}    /    {price['changed_cells']} changed "
            + ("reading" if price["changed_cells"] == 1 else "readings"),
            25,
            "#ffffff",
            700,
        )
        label(start + 460, 194, f"{price['affected_types']} types", 20, gold, 700, "end")
        for i, ids in enumerate(ex["clique_partition"]):
            y = 244 + 57 * i
            label(start, y + 6, f"K{len(ids)}", 17, muted, 700)
            add(
                f'<path d="M{start + 65} {y}h{(len(ids) - 1) * 61}" '
                'stroke="#729b9e" stroke-width="2"/>'
            )
            for j, job in enumerate(ids):
                x = start + 65 + j * 61
                edit = columns[job][:4] != ex["old_columns"][job]
                assert edit == (j == 6)
                if edit:
                    add(
                        f'<rect x="{x - 22}" y="{y - 22}" width="44" height="44" '
                        f'rx="7" fill="{gold}"/>'
                    )
                else:
                    add(
                        f'<circle cx="{x}" cy="{y}" r="21" fill="#16343b" '
                        f'stroke="{green}" stroke-width="1.5"/>'
                    )
                label(x, y + 6, job, 17, "#111b23" if edit else green, 700, "middle")
    label(
        38,
        505,
        "Circle = kept     /     Square = edited     /     Numbers are job IDs. Anchors 0 and 1 are omitted.",
        18,
    )
    return "\n".join(out + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    print(render(), end="")
