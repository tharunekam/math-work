#include <lean/lean.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Lean_Environment(uint8_t);
extern lean_object *l_Lean_readModuleData(lean_object *);
extern lean_object *lean_name_mk_string(lean_object *, lean_object *);
extern uint8_t lean_name_eq(lean_object *, lean_object *);

static lean_object *name_from_string(const char *s) {
    char *copy = strdup(s);
    lean_object *n = lean_box(0);
    for (char *p=strtok(copy,"."); p; p=strtok(NULL,"."))
        n=lean_name_mk_string(n,lean_mk_string(p));
    free(copy);
    return n;
}

static void print_name(lean_object *n) {
    if (lean_is_scalar(n)) return;
    lean_object *prefix=lean_ctor_get(n,0), *suffix=lean_ctor_get(n,1);
    print_name(prefix);
    if (!lean_is_scalar(prefix)) putchar('.');
    if (!lean_is_scalar(suffix) && lean_is_string(suffix))
        fputs(lean_string_cstr(suffix),stdout);
    else printf("%zu",lean_unbox(suffix));
}

int w104_registered_axioms(const char *path, const char *target) {
    lean_initialize_runtime_module();
    if (!lean_io_result_is_ok(initialize_Lean_Environment(1))) return 2;
    lean_io_mark_end_initialization();
    lean_object *result=l_Lean_readModuleData(lean_mk_string(path));
    if (!lean_io_result_is_ok(result)) return 3;
    lean_object *data=lean_ctor_get(lean_io_result_get_value(result),0);
    lean_object *exts=lean_ctor_get(data,4), *name=name_from_string(target);
    for (size_t e=0; e<lean_array_size(exts); ++e) {
        lean_object *entry=lean_array_get_core(exts,e), *key=lean_ctor_get(entry,0);
        if (lean_is_scalar(key)) continue;
        lean_object *last=lean_ctor_get(key,1);
        if (lean_is_scalar(last) || !lean_is_string(last) || strcmp(lean_string_cstr(last),"exportedAxiomsExt"))
            continue;
        lean_object *rows=lean_ctor_get(entry,1);
        for (size_t i=0; i<lean_array_size(rows); ++i) {
            lean_object *row=lean_array_get_core(rows,i);
            if (!lean_name_eq(name,lean_ctor_get(row,0))) continue;
            lean_object *axioms=lean_ctor_get(row,1);
            printf("pinned Lean CollectAxioms export: %zu declarations\n%s depends on:",lean_array_size(rows),target);
            unsigned mask=0;
            const char *allowed[]={"propext","Classical.choice","Quot.sound"};
            for (size_t j=0; j<lean_array_size(axioms); ++j) {
                lean_object *ax=lean_array_get_core(axioms,j);
                putchar(' '); print_name(ax);
                unsigned b=0;
                for (; b<3; ++b) if (lean_name_eq(ax,name_from_string(allowed[b]))) break;
                mask |= 1u<<b;
            }
            putchar('\n');
            return mask==7?0:4;
        }
    }
    return 5;
}
