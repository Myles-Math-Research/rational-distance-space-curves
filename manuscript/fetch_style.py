"""Obtain the pinned JMLR style without replacing a file already present."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--from-file", type=Path, help="Use a saved copy instead of downloading")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    target = folder / "jmlr2e.sty"
    if not target.exists():
        if args.from_file:
            data = args.from_file.read_bytes()
        else:
            with urlopen(STYLE_URL, timeout=40) as response:
                data = response.read(1024 * 1024)
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Wrong SHA-256. Check the style revision and LF line endings.")
        with target.open("xb") as f:
            f.write(data)
    verify_style(folder)
    print("Verified jmlr2e.sty", STYLE_SHA)


if __name__ == "__main__":
    main()
