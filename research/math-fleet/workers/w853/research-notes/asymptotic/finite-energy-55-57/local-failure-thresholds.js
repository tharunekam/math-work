const fs=require("fs"),n=+process.argv[2],L=+process.argv[3];
const base=fs.readFileSync('small-fine-probe-'+n+'.js','utf8');
const needle='const gap=test(a,b,Math.max(net[k],hnet[k]-loss),pre,caps[k-1],caps[k]).remaining;';
const ins=needle+'if(le(gap,q(1,1000000))){const need=ceilMicro(mul(-1,test(a,b,0,pre,caps[k-1],caps[k]).remaining))+2;module.exports.failures.push({k,cap:caps[k],rawMinimum:highRows[0].rawVarianceFloor[k],gainMinimum:need+loss,baseMinimum:need});}';
if(!base.includes(needle))throw Error("threshold hook");
fs.writeFileSync("local-failure-"+n+".js",base.replace(needle,ins)+'\nmodule.exports.failures=[];\n');
const m=require("./local-failure-"+n),row=require("./inputs-58-60.json").records.find(r=>r.order===n),l=Math.floor(1e5*L/n**2),h=l+1;
const p=m.prepare(m.q(l,1e5),m.q(h,1e5));m.specs[0]=[l,h,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1];
try{m.conditional(0,[row]);}catch(e){if(!/^joint cell /.test(e.message))throw e;}
console.log(JSON.stringify({n,L,spec:m.specs[0],failures:m.failures}));
