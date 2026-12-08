"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname,root=path.resolve(dir,".."),source=path.join(root,"rank-five-shorter"),read=x=>JSON.parse(fs.readFileSync(x));
const {collectRows}=require(path.join(source,"directed.cjs")),{first,after,classifyLate}=require(path.join(source,"extend.cjs"));
const history=collectRows(),inputs=[];
for(const len of [14,15,16,17]){let rows=first(history,len);for(let stage=2;stage<=18-len;stage++){let found=[];
 for(let i=0;i<rows.length;i+=64){const z=read(path.join(source,"level-"+stage+"-"+len,"range-"+String(i).padStart(4,"0")+".json"));assert.equal(z.start,i);for(const [a,r]of z.records.entries())assert.deepEqual({origin:r.origin,suffix:r.suffix,row:r.row},rows[i+a]);found.push(...z.records);}
 rows=after(found);}inputs.push(...rows);}
assert.equal(inputs.length,3237);assert.equal(new Set(inputs.map(x=>x.row.join(","))).size,3237);
const modelSource=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n");
const create=Function(modelSource+";return makeWideTail")();
const nextSource=fs.readFileSync(path.join(root,"rank-five-18-boundaries/next/replay.cjs"),"utf8");
const possibleNext=Function(nextSource.slice(nextSource.indexOf("function possibleNext"),nextSource.indexOf("const flat="))+";return possibleNext")();
function mulcert(row){const powers=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,2n**104n];let a=4194304n,b=4196191n;for(const t of [...powers,...row.map(BigInt)]){a*=t+1n;b*=t}if(b<a)throw Error('nonpositive deficit');return (b-a)*10n**26n/b}

function scan(start,end){const model=create({rank:5,minRRoot:2**56}),records=[];for(let i=start;i<end;i++){const v=classifyLate(inputs[i],model,mulcert,possibleNext);const {origin,suffix,row,...data}=v;records.push({index:i,...data});}return {start,end,records};}
if(require.main===module){const start=Number(process.argv[2]||0),end=Number(process.argv[3]||Math.min(start+100,inputs.length));const actual=scan(start,end),file=path.join(dir,"range-"+String(start).padStart(4,"0")+".json");if(fs.existsSync(file))assert.deepEqual(actual,read(file));console.log(JSON.stringify(actual));}
module.exports={scan,inputs};
