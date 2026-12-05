#include <pari/pari.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  FILE *input = fopen(argv[1], "r");
  if (!input) return 2;
  char buffer[256], prime[128];
  unsigned long count = 0, expected = strtoul(argv[2], NULL, 10);
  pari_init(8000000, 500000);
  while (fgets(buffer, sizeof buffer, input)) {
    if (sscanf(buffer, "%*s %*s %*s %*s %127[0-9]", prime) != 1) return 3;
    pari_sp saved = avma;
    if (!isprime(strtoi(prime))) {
      fprintf(stderr, "unproved candidate: %s", buffer);
      return 1;
    }
    avma = saved;
    ++count;
  }
  if (ferror(input) || count != expected) return 4;
  fclose(input);
  printf("PARI isprime certified all %lu prime residuals\n", count);
  pari_close();
  return 0;
}
