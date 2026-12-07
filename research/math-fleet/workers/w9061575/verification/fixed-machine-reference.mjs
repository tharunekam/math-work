import {cutoff, executeMachine, terminalValue as ordinary} from "./fused-machine-reference.mjs";
export {cutoff};

function fixedValue(x, index) {
  const result = ordinary(x, index);
  if (result !== undefined) return result;
  return fixedValue(x, index - 1) - fixedValue(Math.floor(x / cutoff(index)), index - 1);
}

export function terminalValue(x, index) {
  return index <= 4 ? fixedValue(x, index) : ordinary(x, index);
}

export function machineReference(x, a, limit = Infinity) {
  return executeMachine(x, a, terminalValue, limit);
}
