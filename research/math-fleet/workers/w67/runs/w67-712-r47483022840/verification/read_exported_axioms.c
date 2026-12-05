/* Read only OLeans produced by the local pinned 4.33.1 compiler.
 * Lean.Util.CollectAxioms serializes the transitive axiom list of every exported
 * declaration into this named environment extension before writing the OLean. */
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Lean_Environment(uint8_t builtin, lean_object *world);
extern lean_object *l_Lean_readModuleData(lean_object *file, lean_object *world);
static int join_name(lean_object *n, char *out, size_t capacity) {
    if (lean_is_scalar(n)) { out[0] = 0; return 0; }
    if (lean_obj_tag(n) != 1 && lean_obj_tag(n) != 2) return -1;
    int used = join_name(lean_ctor_get(n, 0), out, capacity);
    if (used < 0 || (size_t)used >= capacity) return -1;
    lean_object *piece = lean_ctor_get(n, 1);
    int size = lean_obj_tag(n) == 1
        ? snprintf(out + used, capacity - used, "%s%s", used ? "." : "", lean_string_cstr(piece))
        : snprintf(out + used, capacity - used, "%s%zu", used ? "." : "", lean_unbox(piece));
    return size < 0 || (size_t)size >= capacity - used ? -1 : used + size;
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    lean_initialize_runtime_module();
    lean_object *init = initialize_Lean_Environment(1, lean_io_mk_world());
    if (lean_io_result_is_error(init)) { lean_io_result_show_error(init); return 3; }
    lean_io_mark_end_initialization();
    lean_object *r = l_Lean_readModuleData(lean_mk_string(argv[1]), lean_io_mk_world());
    if (lean_io_result_is_error(r)) { lean_io_result_show_error(r); return 4; }
    lean_object *mod = lean_ctor_get(lean_io_result_get_value(r), 0);
    /* ModuleData's five pointer fields are imports, constNames, constants,
       extraConstNames and extension entries. The Boolean flag is unboxed. */
    lean_object *names = lean_ctor_get(mod, 1), *entries = lean_ctor_get(mod, 4);
    if (!lean_is_array(names) || !lean_is_array(entries)) return 5;
    lean_object *axs = NULL;
    char label[4096];
    const char *key = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";
    for (size_t i = 0; i < lean_array_size(entries); ++i) {
        lean_object *entry = lean_array_get_core(entries, i);
        if (join_name(lean_ctor_get(entry,0), label, sizeof(label)) < 0) return 6;
        if (!strcmp(label, key)) { axs = lean_ctor_get(entry, 1); break; }
    }
    if (!axs || !lean_is_array(axs)) return 7;
    for (int target = 2; target < argc; ++target) {
        int declared = 0, found = 0;
        for (size_t i = 0; i < lean_array_size(names); ++i) {
            if (join_name(lean_array_get_core(names, i), label, sizeof(label)) < 0) return 8;
            if (!strcmp(argv[target], label)) { declared = 1; break; }
        }
        if (!declared) return 9;
        for (size_t i = 0; i < lean_array_size(axs); ++i) {
            lean_object *entry = lean_array_get_core(axs, i);
            if (join_name(lean_ctor_get(entry, 0), label, sizeof(label)) < 0) return 10;
            if (strcmp(argv[target], label)) continue;
            lean_object *vals = lean_ctor_get(entry, 1);
            if (!lean_is_array(vals)) return 11;
            printf("%s #[", label);
            for (size_t j = 0; j < lean_array_size(vals); ++j) {
                if (join_name(lean_array_get_core(vals, j), label, sizeof(label)) < 0) return 12;
                printf("%s%s", j ? ", " : "", label);
            }
            printf("]\n"); found = 1; break;
        }
        if (!found) return 13;
    }
    return 0;
}
