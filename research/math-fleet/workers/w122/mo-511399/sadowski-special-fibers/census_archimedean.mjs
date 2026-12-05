import { readFileSync, writeFileSync, existsSync, renameSync, mkdirSync } from 'node:fs';
import { gzipSync } from 'node:zlib';
import { join } from 'node:path';
import { ellipticRatios, latticeLower } from './archimedean_tools.mjs';

const [source, destination, startArg, endArg] = process.argv.slice(2);
const models=JSON.parse(readFileSync(source,'utf8'));
mkdirSync(destination,{recursive:true});
for(let index=Number(startArg);index<Number(endArg);index++){
    const model=models[index];
    const output=join(destination,model.abc.join('-')+'.json.gz');
    if(existsSync(output)) continue;
    const rank=model.rank;
    const power=(model.indexDigitsPerRank ?? 13)*rank+3;
    const h1=power+102, h2=power+2;
    const maxExtra=40;
    const scale1=(rank+1)*h1+12, scale2=(rank+1)*h2+12;
    const data={coefficients:model.abc.map(String),points:model.points};
    const angles=ellipticRatios(data,scale1+maxExtra+85,8);
    const runs=[];
    for(const [scale,height] of [[scale1,h1],[scale2,h2]]){
        for(let extra=0;extra<=maxExtra;extra+=5){
            try{
                runs.push(latticeLower(angles,scale+extra,height));
                break;
            }catch(e){
                if(!String(e).includes('Gram certificate below goal')||extra===maxExtra)throw e;
            }
        }
    }
    const upperPower=(s,h)=>2*(power+8+s-h);
    const first=upperPower(runs[0].scaleDigits,h1);
    if(first>=4000)throw Error('second height outside uniform bound');
    const final=upperPower(runs[1].scaleDigits,h2);
    const cert={abc:model.abc,rank,runs,originalInputExponent:final};
    writeFileSync(output+'.tmp',gzipSync(JSON.stringify(cert)));
    renameSync(output+'.tmp',output);
    if(index<2 || index%25===0)console.log(index,model.abc,final);
}
