export function partitionSkylineFrontier(state) {
  const clone = value => JSON.parse(JSON.stringify(value));
  const frozen = clone(state);
  const result = {
    originalStatus: frozen.status,
    priorNodes: frozen.nodes,
    priorMetrics: frozen.metrics,
    previouslyExhaustedRootChoices: 0,
    originalRootChoices: [],
    partitions: [],
  };
  if (frozen.status !== "running") {
    result.terminalState = frozen;
    return result;
  }
  const root = frozen.frames[0];
  if (!root?.entered || !Array.isArray(root.choices) ||
      !Number.isInteger(root.cursor) || root.cursor < 0 || root.cursor > root.choices.length) {
    throw Error("Root frame has not been initialized");
  }
  const active = frozen.frames.length > 1 ? root.cursor - 1 : null;
  if (active !== null && (active < 0 ||
      JSON.stringify(frozen.frames[1].placed) !== JSON.stringify(root.choices[active].tile))) {
    throw Error("Active root choice does not match its child");
  }
  const first = active ?? root.cursor;
  result.previouslyExhaustedRootChoices = first;
  result.originalRootChoices = clone(root.choices);
  for (let index = first; index < root.choices.length; index++) {
    const frontier = clone(frozen);
    const newRoot = frontier.frames[0];
    newRoot.choices = newRoot.choices.slice(0, index + 1);
    if (index !== active) {
      frontier.frames = [newRoot];
      newRoot.cursor = index;
    }
    frontier.nodes = 0;
    frontier.metrics = Object.fromEntries(Object.keys(frontier.metrics).map(key => [key, 0]));
    frontier.rootPartition = {
      rootChoiceIndex: index,
      rootInterval: [index, index + 1],
      originalRootChoiceCount: root.choices.length,
      originalNodeCount: frozen.nodes,
    };
    result.partitions.push({
      rootChoiceIndex: index,
      rootChoice: clone(root.choices[index]),
      resumedActiveSubtree: index === active,
      state: frontier,
    });
  }
  return result;
}
