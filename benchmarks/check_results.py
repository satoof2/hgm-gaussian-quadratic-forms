"""Reconstruct Tables 1 and 2 and compare it with both manuscripts."""
import csv
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    with (ROOT / "benchmarks" / "results" / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def verify(line):
    print(line)
    for lang in ("en", "ja"):
        source = ROOT / "paper" / lang / "main.md"
        if line not in source.read_text(encoding="utf-8").splitlines():
            raise ValueError(f"Table mismatch in {source}: {line}")


def timing_table():
    main = read("inversion.csv")
    separate = read("inversion-50.csv")
    for n in ("3", "7", "20", "50"):
        data = separate if n == "50" else main
        rows = [r for r in data if r["tol"] == "1e-10" and r["n"] == n]
        values = {(r["id"], r["method"]): r for r in rows}
        ids = sorted({r["id"] for r in rows})
        if len(ids) != 100 or len(values) != len(rows):
            raise ValueError(f"Missing cases or duplicate timings in dimension {n}")

        def compare(method, reduced, condition):
            ratios = []
            for case in ids:
                a, b = values[case, method], values[case, reduced]
                if a[condition] == b[condition] == "True":
                    ratios.append(float(a["ms"])/float(b["ms"]))
            wins = sum(r > 1 for r in ratios)
            return f"{wins}/{len(ratios)}", median(ratios)

        base = "normal" if n == "50" else "reduced"
        wins, ratio = compare("new", base, "passed")
        print(n, "direct / reduced", compare("init", base, "passed"))
        checked = "— | —"
        if n != "50":
            cwins, cratio = compare("new", "checked", "both")
            checked = f"{cwins} | {cratio:.3g}"
        verify(f"| {n} | {wins} | {ratio:.3g} | {checked} |")


def main():
    detail = read("detail.csv")
    adaptive = read("adaptive.csv")
    for n in ("3", "7", "20", "50"):
        counts = []
        for method in ("imhof", "init", "full", "reduced"):
            rows = [r for r in detail if r["n"] == n and r["method"] == method]
            if len(rows) != 100 or len({r["id"] for r in rows}) != 100:
                raise ValueError((n, method))
            counts.append(sum(r["1e-10"] == "pass" for r in rows))
        row, = (r for r in adaptive if r["n"] == n and r["kind"] == "all"
                and r["method"] == "adaptive" and r["target"] == "1e-10")
        if int(row["total"]) != 100:
            raise ValueError(n)
        counts.insert(1, int(row["pass"]))
        line = "| " + " | ".join([n, *map(str, counts)]) + " |"
        verify(line)
    timing_table()


if __name__ == "__main__":
    main()
