"""Check the exponent arithmetic independently of the Lean source generator."""
from fractions import Fraction as F
import json


def check():
    critical = F(1, 5) + F(1, 1000)
    squared = 2 * critical
    mean = 1 + squared
    density = 2 * mean
    window = F(29, 45)
    threshold = 1 - 1 / density
    slack = 1 - density * (1 - window)
    assert (critical, squared, mean, density, threshold, slack) == (
        F(201, 1000), F(201, 500), F(701, 500), F(701, 250), F(451, 701), F(17, 5625))
    assert threshold < window < F(19, 29) < F(2, 3)
    stronger_critical = F(4, 25)
    stronger_density = 2 * (1 + 2 * stronger_critical)
    registered_window = F(5, 8)
    assert F(1, 2) < registered_window < window
    assert stronger_density == F(66, 25) < F(8, 3)
    conditional_slack = 1 - stronger_density * (1 - registered_window)
    assert conditional_slack == F(1, 100)
    assert 1 - density * (1 - registered_window) == -F(103, 2000)
    return {
        "known_critical_line_exponent_with_log": "1/5",
        "chosen_log_loss": "1/1000",
        "tuned_density": str(density),
        "window": str(window),
        "unconditional_slack": str(slack),
        "critical_line_hypothesis": str(stronger_critical),
        "conditional_density": str(stronger_density),
        "conditional_window": str(registered_window),
        "conditional_slack": str(conditional_slack),
        "tuned_density_slack_at_registered_window": str(-F(103, 2000)),
    }


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
