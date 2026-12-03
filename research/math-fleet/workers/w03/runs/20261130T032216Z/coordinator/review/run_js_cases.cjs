#!/usr/bin/env node
// Independent runner: expose only bare V8 builtins to the adapter under test.
const fs = require('node:fs');
const vm = require('node:vm');
const [adapterPath, casesPath] = process.argv.slice(2);
if (!adapterPath || !casesPath) throw new Error('usage: run_js_cases.cjs ADAPTER CASES');
const source = fs.readFileSync(adapterPath, 'utf8');
const cases = JSON.parse(fs.readFileSync(casesPath, 'utf8'));
const context = vm.createContext({});
vm.runInContext(source, context, { filename: adapterPath, timeout: 20000 });
const capabilities = vm.runInContext(`({crypto: typeof crypto, TextEncoder: typeof TextEncoder,
  atob: typeof atob, btoa: typeof btoa, structuredClone: typeof structuredClone,
  BigInt: typeof BigInt, Uint8Array: typeof Uint8Array})`, context);
const results = [];
for (const item of cases) {
  context.__caseJson = JSON.stringify(item);
  const result = vm.runInContext(`(() => {
    const c = JSON.parse(__caseJson);
    const api = globalThis.MathFleetWorkerCoordinator;
    const before = JSON.stringify(c);
    try {
      let value;
      if (c.method === 'plan') value = api.plan(c.raw, c.action, c.blob, c.head);
      else if (c.method === 'verifyProposal') value = api.verifyProposal(c.proposal, c.raw, c.blob, c.head);
      else if (c.method === 'content') value = api.content(c.input);
      else if (c.method === 'digest') value = api.digest(c.input);
      else if (c.method === 'gitBlobSHA') value = api.gitBlobSHA(c.input);
      else if (c.method === 'timepoint') value = String(api.timepoint(c.input));
      else if (c.method === 'iso') value = api.iso(BigInt(c.input));
      else if (c.method === 'validate') { api.validate(c.input); value = null; }
      else throw new Error('unknown test method');
      return {id:c.id, ok:true, value, inputsUnchanged: before === JSON.stringify(c)};
    } catch (e) {
      return {id:c.id, ok:false, error:String(e && e.message || e),
        inputsUnchanged: before === JSON.stringify(c)};
    }
  })()`, context, { timeout: 15000 });
  results.push(result);
}
process.stdout.write(JSON.stringify({capabilities, results}, null, 2) + '\n');
