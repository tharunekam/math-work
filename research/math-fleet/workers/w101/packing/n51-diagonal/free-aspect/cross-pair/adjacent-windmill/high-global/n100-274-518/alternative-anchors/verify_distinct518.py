"""Verify the 19-tile square against the registered packing theorem."""
from verify_seven_panel_boards import GEOMETRY, check, environment_with_tables, pinned


def main():
    env = environment_with_tables()
    source = pinned(GEOMETRY / "contact-deformation" / "FirstDistinct518.lean",
                    "e680199dd131f9e4317bde4706d1eb51f0eee92c")
    check("FirstDistinct518", source, env,
          ["W101.FirstDistinct518.packing", "W101.FirstDistinct518.tiles"])


if __name__ == "__main__":
    main()
