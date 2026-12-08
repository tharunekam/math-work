#include <lean/lean.h>
#include <stdio.h>
#include <inttypes.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *runtime_initialize_NativeRow(uint8_t);
extern lean_object *witeg_row(lean_object *, lean_object *, lean_object *);

int main(void) {
    lean_initialize_runtime_module();
    lean_object *status = runtime_initialize_NativeRow(1);
    if (lean_io_result_is_error(status)) {
        lean_io_result_show_error(status);
        return 2;
    }
    lean_dec(status);
    lean_io_mark_end_initialization();
    unsigned w, zExp, mode;
    while (scanf("%u %u %u", &w, &zExp, &mode) == 3) {
        if (w <= 1 || mode > 2 || zExp == 0) return 3;
        lean_object *row = witeg_row(lean_unsigned_to_nat(w), lean_unsigned_to_nat(zExp), lean_unsigned_to_nat(mode));
        if (lean_is_scalar(row) || lean_ctor_num_objs(row) != 4) return 4;
        printf("%u", w);
        for (unsigned i = 0; i < 4; i++) {
            lean_object *v = lean_ctor_get(row, i);
            if (!lean_is_scalar(v)) return 5;
            printf(" %zu", (size_t) lean_unbox(v));
        }
        putchar('\n');
        fflush(stdout);
        lean_dec(row);
    }
    return ferror(stdin) ? 6 : 0;
}
