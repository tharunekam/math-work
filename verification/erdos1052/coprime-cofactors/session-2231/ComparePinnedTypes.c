/* Compare genuine Lean module types without constructing or altering any environment. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Lean_Environment(uint8_t, lean_object *);
extern lean_object *l_Lean_readModuleDataParts(lean_object *);
extern lean_object *l_Lean_ConstantInfo_type(lean_object *);
extern uint8_t l_Lean_ConstantInfo_isTheorem(lean_object *);
extern uint8_t lean_expr_eqv(lean_object *, lean_object *);
extern uint8_t lean_expr_equal(lean_object *, lean_object *);

static int matches(lean_object *name, const char *text, size_t len) {
    if (lean_is_scalar(name)) return len == 0;
    if (lean_obj_tag(name) != 1) return 0;
    const char *piece = lean_string_cstr(lean_ctor_get(name, 1));
    size_t n = strlen(piece);
    if (n > len || memcmp(text + len - n, piece, n)) return 0;
    if (n == len) return lean_is_scalar(lean_ctor_get(name, 0));
    return text[len-n-1] == '.' && matches(lean_ctor_get(name, 0), text, len-n-1);
}

static lean_object *read_type(const char *file, const char *target, int private) {
    const char *ext[] = {"", ".server", ".private"};
    unsigned count = private ? 3 : 1;
    lean_object *paths = lean_alloc_array(count, count);
    for (unsigned i = 0; i < count; ++i) {
        size_t n = strlen(file) + strlen(ext[i]) + 1;
        char *p = malloc(n);
        if (p == NULL) exit(2);
        snprintf(p, n, "%s%s", file, ext[i]);
        lean_array_set_core(paths, i, lean_mk_string(p));
        free(p);
    }
    lean_object *result = l_Lean_readModuleDataParts(paths);
    if (lean_io_result_is_error(result)) { fprintf(stderr,"module read failed: %s\n",file); exit(3); }
    lean_object *parts = lean_io_result_get_value(result);
    if (lean_array_size(parts) != count) exit(4);
    lean_object *data = lean_ctor_get(lean_array_get_core(parts, count-1), 0);
    lean_object *names = lean_ctor_get(data, 1), *cs = lean_ctor_get(data, 2);
    if (lean_array_size(names) != lean_array_size(cs)) exit(5);
    for (size_t i = 0; i < lean_array_size(cs); ++i) {
        if (!matches(lean_array_get_core(names, i), target, strlen(target))) continue;
        lean_object *c = lean_array_get_core(cs, i);
        if (private && !l_Lean_ConstantInfo_isTheorem(c)) {
            fprintf(stderr,"missing private theorem payload: %s\n",target); exit(6);
        }
        return l_Lean_ConstantInfo_type(c);
    }
    fprintf(stderr,"constant not found in %s: %s\n",file,target); exit(7);
}

int main(int argc, char **argv) {
    if (argc != 5) {fputs("usage: ComparePinnedTypes supplied.olean theorem consumer.olean theorem\n",stderr); return 1;}
    lean_initialize_runtime_module();
    lean_object *init = initialize_Lean_Environment(1, lean_box(0));
    if (lean_io_result_is_error(init)) return 8;
    lean_io_mark_end_initialization();
    lean_object *provided = read_type(argv[1], argv[2], 0);
    lean_object *proof = read_type(argv[1], argv[2], 1);
    lean_object *consumer = read_type(argv[3], argv[4], 1);
    if (lean_obj_tag(consumer) != 7) {fputs("consumer has no forall binder\n",stderr); return 9;}
    lean_object *required = lean_ctor_get(consumer, 1);
    if (!lean_expr_equal(provided, proof)) {fputs("public/private theorem types differ\n",stderr); return 10;}
    if (!lean_expr_eqv(provided, required)) {fputs("types are not alpha-equivalent\n",stderr); return 11;}
    printf("public and private types of %s agree exactly\n", argv[2]);
    printf("Lean.Expr.eqv accepts that type as the first binder of %s\n",argv[4]);
    printf("including binder names and annotations, structural equality = %s\n",lean_expr_equal(provided,required)?"true":"false");
    return 0;
}
