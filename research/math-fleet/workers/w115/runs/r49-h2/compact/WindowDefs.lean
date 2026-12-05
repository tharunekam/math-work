import Phantom

namespace W115Phantom

def smallWindow : Window :=
  ⟨2 * 2^16 * z^16, (2^16+1) * (z^16+1), 2*2^16, 2^16+1, 16⟩
def largeWindow : Window :=
  ⟨2 * 2^80 * z^16, (2^80+1) * (z^16+1), 2, 1, 0⟩

end W115Phantom
