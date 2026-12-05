"""Verify the source matches recorded in README.md against immutable Git blobs."""
import argparse
from difflib import SequenceMatcher
import re
import subprocess

ASSEMBLIES = {181096: 'b9a981b79c5059767ecf1926879ed1759eb70980',
 181461: 'dd185cc9691c97be4c09e206542f18eb81a0cb8d'}

# assembly PR, scope, earlier PR, earlier blob, lines in scope, aligned, longest block
SOURCES = [(181096, 'RedScope', 52133, 'aa562db4fc0fa3db0da06ca8c30138b85333194c', 37, 37, 28),
 (181096, 'ChildH1', 78777, '8a00c78ae3c5c33e4eafcea82cd507b62cfb038f', 249, 248, 234),
 (181096, 'ChildH2', 111286, 'ed79a90e2ac3d0e9cfb3c232db9976434385e333', 9833, 9832, 1963),
 (181096, 'ChildH2', 98033, '2950af977528f8ad51d92890b64bfa868f8cc9f0', 9833, 1195, 439),
 (181461, 'RedScope', 76028, 'f60a687e1b919a8da1ec4dc6fc2ae16b254bfe3e', 164, 164, 164),
 (181461, 'ChildH1', 128047, 'b90cf97ee426e240aa35da107d2f05e667bf500a', 980, 979, 368),
 (181461, 'ChildH2', 130336, '5a5205834568129f9eb2ccc7a3b5941e98b0f144', 781, 780, 421),
 (181461, 'ChildH3', 126913, '15a2003ed63e957e839e019e9ca80ede18c2649a', 1821, 1820, 1222),
 (181461, 'ChildH4', 128984, '4b91be037cebd168cfa7e0c85c4dd789ab0fa85e', 1206, 1205, 723)]


def blob(repository, sha):
    return subprocess.check_output(
        ["git", "--git-dir", repository, "cat-file", "blob", sha], text=True
    )


def comparison_lines(source):
    source = re.sub(r"/\*[\s\S]*?\*/", "", source)
    source = re.sub(r"/-[\s\S]*?-/", "", source)
    lines = []
    for line in source.splitlines():
        line = line.split("--", 1)[0].strip()
        if len(line) >= 10 and not line.startswith("import "):
            lines.append(re.sub(r"\s", "", line))
    return lines


def compare(repository):
    assemblies = {pr: blob(repository, sha) for pr, sha in ASSEMBLIES.items()}
    for pr, scope, origin, sha, line_count, matched, longest in SOURCES:
        section = re.search(
            rf"^(?:namespace|section) {scope}\n([\s\S]*?)^end {scope}\s*$",
            assemblies[pr], flags=re.MULTILINE,
        )
        if section is None:
            raise ValueError(f"Scope {scope} missing from PR {pr}")
        target = comparison_lines(section.group(1))
        source = comparison_lines(blob(repository, sha))
        blocks = SequenceMatcher(None, source, target).get_matching_blocks()
        actual = (len(target), sum(block.size for block in blocks), max(block.size for block in blocks))
        if actual != (line_count, matched, longest):
            raise ValueError(f"PR {pr}, {scope}, source {origin}: unexpected result {actual}")
        print(f"PR {pr} {scope} from #{origin}: {matched}/{line_count}, longest {longest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", help="bare Git repository containing the cited source blobs")
    compare(parser.parse_args().repository)
