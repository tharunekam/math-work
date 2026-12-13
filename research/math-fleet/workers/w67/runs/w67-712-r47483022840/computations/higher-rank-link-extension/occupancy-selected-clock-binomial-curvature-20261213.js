function binomialCurvatureReplay(source, prior, prev, local, baseline) {
  const needle = "curve=pref*(BigInt(e)*BigInt(e-1)/2n)*pd*pd*power(right,BigInt(e-2),false)/(S*S*S)";
  const oldTail = "let oldUpper=BigInt(old.upperNumerator),newUpper=oldUpper-delta";
  if (!source.includes(needle) || !source.includes(oldTail)) throw Error("source pin");
  source = source.replace(needle, needle + "; let bin=BigInt(e)*BigInt(e-1)/2n; for(let m=3;m<=Math.min(e,5);m++){bin=bin*BigInt(e-m+1)/BigInt(m);curve+=pref*bin*pd**BigInt(m)*power(right,BigInt(e-m),false)/S**BigInt(m+1)}");
  source = source.replace(oldTail, "if(oldSaving!==BigInt(old.oldSelectedSaving)||newSaving<BigInt(old.newSelectedSaving))throw Error('pinned baseline'); delta=newSaving-BigInt(old.newSelectedSaving); " + oldTail);
  return new Function(source+"\nreturn betaCurvatureReplay;")()(prior,prev,local,baseline);
}
