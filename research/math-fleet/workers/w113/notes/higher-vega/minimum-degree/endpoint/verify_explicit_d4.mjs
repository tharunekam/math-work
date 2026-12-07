// Positive integer comparisons from the explicit large-landmark and bounded-index proof.
const K=10n**264n,E=10n**270n,H=10n**132n;
const checks={
  rotation:2n*K*(E+3n*(3n*K-1n)) < E*(3n*K-1n),
  badMass:2n*H*H===2n*K,
  localDegree:E>H,
  localCube:6n**3n*4n*10n**129n< H,
  totalEdit:10n**43n*(1n+2n*H)<K,
  cyclicShortfall:10n**42n+4n*10n**269n<E,
  boundedIndex:29997n*27n*K<E,
  indexTwo:3n*35n*6000000n<2n*61n*E
};
if(!Object.values(checks).every(Boolean))throw Error('failed exact comparison');
console.log(JSON.stringify(checks,null,2));
