export function modulesFromProof(lean, target) {
  const front='import IntegralCover\n\nnamespace Erdos142Interval90.IntegralCover\nopen Erdos142Interval90.ResidualSteps\nset_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n';
  if(!lean.startsWith(front))throw Error('unexpected source header');
  const blocks=[];
  const pattern=/private def weights\d+ : List \(Board × Nat\) := \[\n[\s\S]*?\n  decide \+kernel\n\n/g;
  const trunk=lean.slice(front.length).replace(pattern, block=>{
    blocks.push(block.replace('private theorem node','theorem node'));
    return '';
  });
  if(!blocks.length)throw Error('missing checked leaves');
  const result={}, names=[];
  for(let i=0;i<blocks.length;i+=6){
    const label='Lower'+target+'Leaves'+String(i/6).padStart(2,'0');
    names.push(label);
    result[label+'.lean']=front+blocks.slice(i,i+6).join('')+'end Erdos142Interval90.IntegralCover\n';
  }
  result['Lower'+target+'.lean']=names.map(n=>'import '+n).join('\n')+'\n'+front.slice('import IntegralCover\n'.length)+trunk;
  return result;
}
