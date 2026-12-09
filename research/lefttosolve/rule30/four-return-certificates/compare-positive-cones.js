'use strict';
function compare(wide,cones) {
  if(wide.width!==160||cones.width!==100)throw Error('unexpected widths');
  const m=(1n<<100n)-1n,rows=new Map(wide.samples.map(q=>[q.time,q]));
  for(const s of cones.samples){
    const w=rows.get(s.time);
    if(!w||(BigInt('0x'+w.state)&m)!==BigInt('0x'+s.state))throw Error('front at '+s.time);
    const expected=w.firstWhiteFailure;
    if(s.firstWhiteFailure!==(expected!==null&&expected<50?expected:null))throw Error('gate at '+s.time);
  }
  return {matched:cones.samples.length,through_time:cones.time,width:100};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  console.log(JSON.stringify(compare(read(process.argv[2]),read(process.argv[3])),null,2));
}
