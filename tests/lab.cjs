// Optional browser regression. Supply an existing playwright-core and Chromium.
const assert = require('node:assert/strict');
const {chromium} = require('playwright-core');
const {pathToFileURL} = require('node:url');
const {resolve} = require('node:path');
const {mkdirSync} = require('node:fs');
const url = pathToFileURL(resolve(__dirname,'../lab.html')).href;
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_BIN,headless:true,
  args:['--disable-background-networking','--disable-sync','--disable-component-update']});
 try {
  for(const width of [320,375,440,768,860,1024,1280,1440]){
   const page=await browser.newPage({offline:true,viewport:{width,height:850},reducedMotion:'reduce'});
   const requests=[],errors=[];
   page.on('pageerror',e=>errors.push(String(e)));
   page.on('request',r=>{if (r.url()!==url)requests.push(r.url())});
   await page.goto(url);
   const get=sel=>page.locator(sel).innerText();
   const fit=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
   const shot=async(name)=>{
    if(!process.env.SHOTS)return;
    mkdirSync(process.env.SHOTS,{recursive:true});
    await page.screenshot({path:resolve(process.env.SHOTS,name+'-'+width+'.png')});
   };
   await fit();
   await shot("start");
   for(const [step,expected] of [[0,"Ready"],[1,"Ready"],[2,"Hold"],[3,"Ready"]]){
    assert.equal(await get('#second .status'),expected);
    assert.equal(await get('#first .status'),'Ready');
    assert.equal(await get('#word'),step===3?'4':'2');
    await fit();
    if(step===2){await page.evaluate(()=>scrollTo(0,0));await shot('split')}
    await page.click('#next');
   }
   await page.click('#reset');
   assert.equal(await get('#word'),'2');
   for(const [n,count] of [[9,0],[8,2],[7,8],[6,12]]){
    await page.click('[aria-label="'+n+' codes"]');
    assert.equal(await get('#reissue'),String(count));
    assert.equal(await get('#keep'),String(60-count));
    assert.equal(await page.locator('.dot').count(),n*9);
    assert.equal(await page.locator('.dot.changed').count(),count/2);
    await fit();
   }
   await page.click('summary');await fit();
   assert.equal(await get('#cost'),'3 units');
   await page.click('[aria-label="Protect job 6"]');
   assert.notEqual(await get('#cost'),'3 units');
   for(const i of [2,3,4,5,7,8])await page.click('[aria-label="Protect job '+i+'"]');
   assert.equal(await get('#cost'),'Hold');
   await page.click('#clear');
   assert.equal(await get('#cost'),'3 units');
   for(const n of [3,5,7,9,11,17,33,65,129]){
    await page.selectOption('select',String(n));await fit();
    assert.match(await get('#growth'),new RegExp('another '+Math.ceil(Math.log2(n))+' bits'));
   }
   for(const [n,c] of [[3,0],[8,0],[9,2],[24,32],[25,36],[35,76],[36,null]]){
    await page.locator('#jobs').fill(String(n));
    assert.equal(await get('#itemCount'),String(n));
    assert.ok((await get('#costnote')).startsWith(c===null?'Impossible':c+' of '));
   }
   await fit();
   assert.ok(await page.locator('#spareBox').isHidden());
   assert.equal(await page.locator('#guide').evaluate(el=>getComputedStyle(el).fill),'none');
   for(const [n,p,bill,saved,bits] of [[9,1,0,2,4],[25,7,20,16,5],[25,8,18,18,6],[25,17,0,36,6],[35,0,76,0,6]]){
    await page.locator('#jobs').fill(String(n));
    await page.locator('#spares').fill(String(p));
    assert.equal(await get('#saved'),bill+" to replace. "+saved+" saved.");
    assert.equal(await get('#readCount'),"Of "+4*n+" old ID-and-code readings, "+(bill+saved)/2+" change with fixed IDs and "+bill/2+" change with this choice. A reading may be stored many times.");
    assert.ok((await get('#widthnote')).endsWith(bits+" bits."));
    await fit();
    if(p===7) {await page.locator('#chart').evaluate(el=>el.scrollIntoView({block:'center'}));await shot('savings')}
   }
   assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
   console.log('PASS',width,'px all steps, budgets, protections, sizes. No external requests.');
   await page.close();
  }
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
