/* Strict format adapter, not a proof checker.
 * Format source: marijnheule/drat-trim, pinned revision
 * 2e3b2dc0ecf938addbd779d42877b6ed69d9a985, write_lit/printLRATline.
 * This adapter emits addition-only binary DRAT to stdout and metrics to the named file.
 * Positive RUP additions remain valid when deletion records are ignored.
 * Negative (RAT) hints are rejected. Independent drat-trim replay is required.
 * It leaves checker source and frozen input/proof bytes unchanged.
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t bytes_read;

static void fail(const char *message) {
  fprintf(stderr, "clrat_to_drat: %s at byte %" PRIu64 "\n", message, bytes_read);
  exit(2);
}

static int read_byte(FILE *input) {
  int b = getc_unlocked(input);
  if (b != EOF) bytes_read++;
  return b;
}

static int read_int(FILE *input) {
  uint64_t value = 0;
  unsigned shift = 0;
  int b;
  do {
    b = read_byte(input);
    if (b == EOF) fail("truncated variable-length integer");
    if (shift > 28) fail("integer exceeds 32-bit signed magnitude format");
    value |= (uint64_t)(b & 127) << shift;
    shift += 7;
  } while (b & 128);
  if (shift > 7 && (b & 127) == 0) fail("noncanonical variable-length integer");
  if (value > (uint64_t)INT_MAX * 2 + 1) fail("integer magnitude exceeds INT_MAX");
  if (value == 1) fail("negative zero");
  int magnitude = (int)(value >> 1);
  return value & 1 ? -magnitude : magnitude;
}

static void write_int(int literal) {
  unsigned value = (unsigned)abs(literal) * 2U + (literal < 0);
  do {
    putc_unlocked((int)(value & 127U) | (value > 127U ? 128 : 0), stdout);
    value >>= 7;
  } while (value);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: %s proof.clrat input-clause-count metrics.json\n", argv[0]);
    return 2;
  }
  char *end;
  errno = 0;
  long initial = strtol(argv[2], &end, 10);
  if (errno || *end || initial <= 0 || initial > INT_MAX) fail("invalid initial clause count");
  FILE *input = fopen(argv[1], "rb");
  if (!input) fail("cannot open input");
  setvbuf(input, NULL, _IOFBF, 1 << 20);
  setvbuf(stdout, NULL, _IOFBF, 1 << 20);
  int last_id = (int)initial;
  uint64_t additions = 0, deletion_lines = 0, deletions = 0;
  uint64_t literals = 0, hints = 0, negative_hints = 0, rat_lines = 0;
  uint64_t max_clause_length = 0, max_hint_length = 0, empty_clauses = 0;
  int max_variable = 0, max_hint_id = 0, last_addition_empty = 0;
  int prefix;
  while ((prefix = read_byte(input)) != EOF) {
    if (prefix == 'a') {
      int id = read_int(input);
      if (id <= last_id) fail("addition IDs must be positive and strictly increasing");
      last_id = id;
      putc_unlocked('a', stdout);
      uint64_t clause_length = 0, hint_length = 0;
      int x, has_negative = 0;
      while ((x = read_int(input)) != 0) {
        int variable = abs(x);
        if (variable > max_variable) max_variable = variable;
        write_int(x);
        clause_length++;
      }
      putc_unlocked(0, stdout);
      while ((x = read_int(input)) != 0) {
        int hint_id = abs(x);
        if (hint_id >= id) fail("hint references current or future addition ID");
        if (hint_id > max_hint_id) max_hint_id = hint_id;
        if (x < 0) fail("negative RAT hints are not supported in addition-only conversion");
        /* Hints are omitted from DRAT output. */
        hint_length++;
      }
      /* Binary clause terminator was emitted before hints. */
      additions++;
      literals += clause_length;
      hints += hint_length;
      rat_lines += has_negative;
      if (clause_length > max_clause_length) max_clause_length = clause_length;
      if (hint_length > max_hint_length) max_hint_length = hint_length;
      last_addition_empty = clause_length == 0;
      empty_clauses += last_addition_empty;
    } else if (prefix == 'd') {
      /* Deletions may be ignored for positive RUP. */
      int id;
      while ((id = read_int(input)) != 0) {
        if (id < 0 || id > last_id) fail("invalid deletion clause ID");
        /* Skip deletion IDs. */
        deletions++;
      }
      /* No output for deletion records. */
      deletion_lines++;
    } else fail("unknown record prefix");
    if (ferror(stdout)) fail("output error");
  }
  if (ferror(input)) fail("input error");
  if (fclose(input) != 0 || fflush(stdout) != 0) fail("stream close or flush failure");
  FILE *metrics = fopen(argv[3], "w");
  if (!metrics) fail("cannot open metrics output");
  fprintf(metrics,
    "{\n  \"format_adapter_only\": true,\n  \"input_bytes\": %" PRIu64
    ",\n  \"input_clause_count\": %ld,\n  \"additions\": %" PRIu64
    ",\n  \"deletion_lines\": %" PRIu64 ",\n  \"deleted_clause_ids\": %" PRIu64
    ",\n  \"added_literals\": %" PRIu64 ",\n  \"hints\": %" PRIu64
    ",\n  \"negative_hints\": %" PRIu64 ",\n  \"additions_with_negative_hints\": %" PRIu64
    ",\n  \"max_clause_length\": %" PRIu64 ",\n  \"max_hint_length\": %" PRIu64
    ",\n  \"max_variable\": %d,\n  \"max_addition_id\": %d,\n  \"max_hint_id\": %d"
    ",\n  \"empty_clause_additions\": %" PRIu64 ",\n  \"last_addition_is_empty\": %s\n}\n",
    bytes_read, initial, additions, deletion_lines, deletions, literals, hints,
    negative_hints, rat_lines, max_clause_length, max_hint_length, max_variable,
    last_id, max_hint_id, empty_clauses, last_addition_empty ? "true" : "false");
  if (fclose(metrics) != 0) fail("metrics close failure");
  return 0;
}
