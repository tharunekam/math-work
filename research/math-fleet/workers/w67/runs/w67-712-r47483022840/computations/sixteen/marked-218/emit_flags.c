/* No symmetry reduction. Write the bit word after appending the new colour last. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int output_c,output_O,output_next;
static int order;
static FILE *destination;

void start_maps(int n, const char *unused, const char *path) {
    (void) unused;
    order = n;
    destination = strcmp(path, "-") == 0 ? stdout : fopen(path, "w");
    if (!destination) abort();
}

void check_map(int seed, const char *source, const uint16_t *link) {
    (void) seed;
    int position = 0;
    for (int i = 0; i < order; ++i) {
        for (int j = i + 1; j < order; ++j) {
            int length = order - j - 1;
            if (fwrite(source + position, 1, length, destination) != (size_t) length) abort();
            position += length;
            if (fputc((link[i] >> j & 1) ? '1' : '0', destination) == EOF) abort();
        }
    }
    if (position != (int) strlen(source)) abort();
    if (fprintf(destination, " %d %u %d\n",output_c,(unsigned) output_O,output_next)<0) abort();
}

void finish_maps(void) {
    if (fclose(destination) != 0) abort();
}
void prepare_root(int n, const char *old, int u) { (void)n; (void)old; (void)u; abort(); }
int root_representative(unsigned opts) { (void)opts; abort(); }
uint64_t expanded(int seed, const char *old, const uint16_t *link) {
    (void)seed; (void)old; (void)link; abort();
}
