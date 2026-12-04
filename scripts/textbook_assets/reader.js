(function(){
  'use strict';
  const data=JSON.parse(document.getElementById('reader-data').textContent);
  const status=document.getElementById('search-status');
  const search=document.getElementById('chapter-search');
  const results=document.getElementById('search-results');
  const nav=document.getElementById('search-navigation');
  const previous=document.getElementById('previous-result');
  const next=document.getElementById('next-result');
  const panel=document.getElementById('contents-panel');
  const toast=document.getElementById('toast');
  let toastTimer, matches=[], selected=-1, searchTimer, activeQuery='';
  const compact=window.matchMedia('(max-width:800px)');
  if(compact.matches)panel.open=false;
  const normalize=s=>s.normalize('NFKC').toLocaleLowerCase();
  const indexed=data.search.map(item=>Object.assign({},item,{normalized:normalize(item.text)}));
  const toolbar=document.querySelector('.reader-toolbar');
  const chapterNavigation=document.getElementById('chapter-navigation');
  const lemmaFilter=document.getElementById('chapter-lemma-filter');
  const lemmaCount=document.getElementById('chapter-lemma-count');
  const lemmaLinks=document.getElementById('chapter-lemma-matches');
  if(lemmaFilter&&lemmaCount&&lemmaLinks){
    const lemmas=Array.from(lemmaLinks.querySelectorAll('li'),row=>{
      const link=row.querySelector('a');
      return {row, searchable:normalize((link.dataset.lemma||'')+' '+link.textContent)};
    });
    lemmaFilter.hidden=false;
    lemmaFilter.addEventListener('input',()=>{
      const query=normalize(lemmaFilter.value.trim());
      let count=0;
      for(const {row,searchable} of lemmas){
        row.hidden=!searchable.includes(query);
        if(!row.hidden)count++;
      }
      lemmaLinks.scrollTop=0;
      lemmaCount.textContent=count+' '+(count===1?'statement':'statements');
    });
  }
  function measureHeaders(){
    const style=document.documentElement.style;
    style.setProperty('--toolbar-height',Math.ceil(toolbar.getBoundingClientRect().height)+'px');
    style.setProperty('--chapter-navigation-height',Math.ceil(chapterNavigation.getBoundingClientRect().height)+'px');
  }
  measureHeaders();
  if('ResizeObserver' in window){
    const headers=new ResizeObserver(measureHeaders);
    headers.observe(toolbar);
    headers.observe(chapterNavigation);
  }else{
    window.addEventListener('resize',measureHeaders);
    document.getElementById('chapter-lemma-index').addEventListener('toggle',measureHeaders);
  }
  function announce(message){toast.textContent=message;toast.classList.add('show');clearTimeout(toastTimer);toastTimer=setTimeout(()=>toast.classList.remove('show'),2200);}
  function reveal(id,openContents){
    const target=document.getElementById(id);
    if(!target)return;
    let node=target;
    while(node){if(node.tagName==='DETAILS')node.open=true;node=node.parentElement;}
    if(openContents&&target.classList.contains('declaration')){
      target.querySelectorAll('details').forEach(detail=>detail.open=true);
    }
    target.scrollIntoView({block:'start',behavior:window.matchMedia('(prefers-reduced-motion:reduce)').matches?'auto':'smooth'});
    target.classList.remove('search-flash');void target.offsetWidth;target.classList.add('search-flash');
    if(!target.hasAttribute('tabindex'))target.setAttribute('tabindex','-1');
    target.focus({preventScroll:true});
  }
  function followHash(){if(location.hash){const id=decodeURIComponent(location.hash.slice(1));reveal(id,true);}}
  window.addEventListener('hashchange',followHash);
  function jumpTo(match){
    if(!match)return;
    history.replaceState(null,'','#'+encodeURIComponent(match.id));
    reveal(match.id,true);
    if(compact.matches)panel.open=false;
  }
  function select(index,jump){
    if(!matches.length)return;
    selected=(index+matches.length)%matches.length;
    results.querySelectorAll('button').forEach((button,i)=>button.setAttribute('aria-current',String(i===selected)));
    const button=results.querySelectorAll('button')[selected];
    if(button)button.scrollIntoView({block:'nearest'});
    if(jump)jumpTo(matches[selected]);
  }
  function appendSnippet(node,text,query){
    const pos=normalize(text).indexOf(query);
    const begin=Math.max(0,pos-40),finish=Math.min(text.length,(pos<0?0:pos)+query.length+95);
    const snippet=text.slice(begin,finish).replace(/\s+/g,' ');
    const hit=normalize(snippet).indexOf(query);
    if(begin)node.appendChild(document.createTextNode('…'));
    if(hit<0){node.appendChild(document.createTextNode(snippet));}
    else{
      node.appendChild(document.createTextNode(snippet.slice(0,hit)));
      const mark=document.createElement('mark');mark.textContent=snippet.slice(hit,hit+query.length);node.appendChild(mark);
      node.appendChild(document.createTextNode(snippet.slice(hit+query.length)));
    }
    if(finish<text.length)node.appendChild(document.createTextNode('…'));
  }
  function runSearch(){
    const query=normalize(search.value.trim());
    activeQuery=query;
    results.replaceChildren();selected=-1;
    if(!query){matches=[];status.textContent='';nav.hidden=true;return;}
    matches=indexed.filter(item=>item.normalized.includes(query));
    status.textContent=matches.length+' '+(matches.length===1?'match':'matches')+' in the full chapter';
    nav.hidden=matches.length===0;
    matches.forEach((item,i)=>{
      const li=document.createElement('li'),button=document.createElement('button');
      button.type='button';button.className='search-result';button.setAttribute('aria-current','false');
      const type=document.createElement('span');type.className='result-type';type.textContent=item.kind+' · '+item.section;
      const title=document.createElement('span');title.className='result-title';title.textContent=item.title;
      const snippet=document.createElement('span');snippet.className='result-snippet';appendSnippet(snippet,item.text,query);
      button.append(type,title,snippet);button.addEventListener('click',()=>select(i,true));li.append(button);results.append(li);
    });
    if(matches.length)select(0,false);
  }
  search.addEventListener('input',()=>{clearTimeout(searchTimer);searchTimer=setTimeout(runSearch,100);});
  search.addEventListener('keydown',event=>{
    if(event.key==='Enter'){
      event.preventDefault();clearTimeout(searchTimer);
      if(normalize(search.value.trim())!==activeQuery)runSearch();
      select(selected<0?0:selected,true);
    }
    if(event.key==='ArrowDown'){event.preventDefault();select(selected+1,false);}
    if(event.key==='ArrowUp'){event.preventDefault();select(selected-1,false);}
    if(event.key==='Escape'){search.value='';runSearch();}
  });
  previous.addEventListener('click',()=>select(selected-1,true));next.addEventListener('click',()=>select(selected+1,true));
  document.addEventListener('keydown',event=>{
    if(event.key==='/'&&!event.ctrlKey&&!event.metaKey&&!/INPUT|TEXTAREA/.test(document.activeElement.tagName)){
      event.preventDefault();panel.open=true;search.focus();
    }
  });
  document.getElementById('expand-formal').addEventListener('click',()=>{
    document.querySelectorAll('details.formal-group,details.lean-code').forEach(detail=>detail.open=true);
    announce('Formal statements and proofs opened');
  });
  document.getElementById('collapse-formal').addEventListener('click',()=>{
    document.querySelectorAll('details.formal-group,details.lean-code,details.declaration-notes,details.source-details,details.proof').forEach(detail=>detail.open=false);
    announce('Returned to the prose');
  });
  document.getElementById('print-prose').addEventListener('click',()=>window.print());
  async function copy(text){
    try{if(navigator.clipboard&&window.isSecureContext){await navigator.clipboard.writeText(text);return;}}catch(_error){}
    const field=document.createElement('textarea');field.value=text;field.setAttribute('readonly','');field.style.position='fixed';field.style.opacity='0';document.body.append(field);field.select();
    const copied=document.execCommand('copy');field.remove();if(!copied)throw Error('Copy unavailable');
  }
  document.querySelectorAll('[data-copy]').forEach(button=>button.addEventListener('click',async()=>{
    try{await copy(data.code[button.dataset.copy]);announce('Lean source copied');}catch(_error){announce('Select the code and copy it with your keyboard');}
  }));
  document.querySelectorAll('[data-download]').forEach(button=>button.addEventListener('click',()=>{
    const item=data.files[button.dataset.download];if(!item)return;
    const blob=new Blob([item.source],{type:'text/plain;charset=utf-8'});const url=URL.createObjectURL(blob);
    const a=document.createElement('a');a.href=url;a.download=item.filename;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);
  }));
  document.querySelectorAll('.narrative table,.metadata-body table').forEach(table=>{
    const wrap=document.createElement('div');wrap.className='table-wrap';table.parentNode.insertBefore(wrap,table);wrap.append(table);
  });
  const errors=[];
  document.querySelectorAll('[data-tex]').forEach(node=>{
    try{
      katex.render(node.dataset.tex,node,{displayMode:node.classList.contains('math-display'),throwOnError:false,strict:'warn',trust:false,output:'htmlAndMathml'});
      if(node.querySelector('.katex-error')){node.classList.add('math-error');errors.push(node.dataset.tex);}
    }catch(error){node.classList.add('math-error');node.setAttribute('title',String(error));errors.push(node.dataset.tex);}
  });

  function installLemmaPreviews(){
    const source=document.getElementById('lemma-previews');
    if(!source)return;
    const previews=JSON.parse(source.textContent);
    if(!Object.keys(previews).length)return;
    const popup=document.createElement('div');
    popup.id='lemma-preview';
    popup.className='lemma-preview';
    popup.setAttribute('role','tooltip');
    popup.hidden=true;
    document.body.append(popup);
    let active=null, previousDescription=null, closeTimer;

    function hide(){
      clearTimeout(closeTimer);
      if(active){
        if(previousDescription===null)active.removeAttribute('aria-describedby');
        else active.setAttribute('aria-describedby',previousDescription);
      }
      active=null;
      popup.hidden=true;
    }
    function position(){
      if(!active)return;
      const anchor=active.getBoundingClientRect();
      const margin=12, gap=8;
      const viewportWidth=document.documentElement.clientWidth;
      const viewportHeight=document.documentElement.clientHeight;
      const navigationBottom=chapterNavigation.getBoundingClientRect().bottom;
      const inIndex=chapterNavigation.contains(active);
      const list=active.closest('#chapter-lemma-matches');
      if(list){
        const listRect=list.getBoundingClientRect();
        if(anchor.bottom<=listRect.top||anchor.top>=listRect.bottom){hide();return;}
      }
      if((!inIndex&&anchor.bottom<=navigationBottom)||anchor.top>=viewportHeight){hide();return;}
      const top=Math.max(margin,navigationBottom+gap);
      const space=viewportHeight-top-margin;
      if(space<48){hide();return;}
      popup.style.maxHeight=Math.min(space,viewportHeight*.62,480)+'px';
      const {width,height}=popup.getBoundingClientRect();
      const below=Math.max(top,anchor.bottom+gap);
      const above=anchor.top-gap-height;
      const preferred=below+height<=viewportHeight-margin||above<top?below:above;
      popup.style.left=Math.max(margin,Math.min(anchor.left,viewportWidth-width-margin))+'px';
      popup.style.top=Math.max(top,Math.min(preferred,viewportHeight-height-margin))+'px';
    }
    function addStatement(label,body){
      const section=document.createElement('section');
      const title=document.createElement('strong');
      title.className='lemma-preview-label';
      title.textContent=label;
      section.append(title,body);
      popup.append(section);
    }
    function show(link){
      if(!link||!Object.hasOwn(previews,link.dataset.lemma))return;
      clearTimeout(closeTimer);
      if(active===link)return;
      hide();
      active=link;
      const item=previews[link.dataset.lemma];
      popup.replaceChildren();
      if(item.statementHtml||item.statement){
        const english=document.createElement('div');
        english.className='lemma-preview-english';
        if(item.statementHtml)english.innerHTML=item.statementHtml;
        else english.textContent=item.statement;
        english.querySelectorAll('a').forEach(link=>link.removeAttribute('href'));
        if(typeof katex!=='undefined')english.querySelectorAll('[data-tex]').forEach(node=>{
          try{
            katex.render(node.dataset.tex,node,{displayMode:node.classList.contains('math-display'),
              throwOnError:false,strict:'warn',trust:false,output:'htmlAndMathml'});
          }catch(_error){node.textContent=node.dataset.tex;}
        });
        addStatement('English',english);
      }
      const lean=document.createElement('pre');
      lean.textContent=item.lean;
      addStatement('Lean',lean);
      previousDescription=link.getAttribute('aria-describedby');
      link.setAttribute('aria-describedby',[previousDescription,popup.id].filter(Boolean).join(' '));
      popup.hidden=false;
      position();
    }
    function closeOutside(related){
      if(!active||(related instanceof Node&&(active.contains(related)||popup.contains(related))))return;
      clearTimeout(closeTimer);
      closeTimer=setTimeout(()=>{
        if(active&&!active.matches(':hover, :focus')&&!popup.matches(':hover'))hide();
      },150);
    }
    document.addEventListener('pointerover',event=>{
      if(event.pointerType==='touch')return;
      const link=event.target.closest('a[data-lemma]');
      if(link&&!(event.relatedTarget instanceof Node&&link.contains(event.relatedTarget)))show(link);
    });
    document.addEventListener('pointerout',event=>{
      if(active&&(active.contains(event.target)||popup.contains(event.target)))closeOutside(event.relatedTarget);
    });
    document.addEventListener('click',event=>{
      if(event.target.closest('a[data-lemma]'))hide();
    });
    document.addEventListener('focusin',event=>show(event.target.closest('a[data-lemma]')));
    document.addEventListener('focusout',event=>{
      if(active===event.target)closeOutside(event.relatedTarget);
    });
    document.addEventListener('keydown',event=>{
      if(event.key==='Escape'&&active){
        event.preventDefault();
        hide();
      }
    });
    window.addEventListener('scroll',position,{passive:true,capture:true});
    window.addEventListener('resize',position);
  }
  installLemmaPreviews();

  const mathCount=document.querySelectorAll('[data-tex]').length;
  window.textbookDiagnostics={mathErrors:errors,mathCount:mathCount,expectedMathCount:data.expectedMathCount,
    mathCoverageMatches:mathCount===data.expectedMathCount,sourceFiles:Object.keys(data.files).length,
    searchItems:data.search.length,proofCount:document.querySelectorAll('details.proof').length,
    expectedProofCount:data.proofCount,solutionCount:document.querySelectorAll('details.proof[data-proof-kind="solution"]').length};
  if('IntersectionObserver' in window){
    const observer=new IntersectionObserver(entries=>{
      const visible=entries.filter(entry=>entry.isIntersecting).sort((a,b)=>a.boundingClientRect.top-b.boundingClientRect.top);
      if(!visible.length)return;
      const id=visible[0].target.id;
      document.querySelectorAll('.toc-list a').forEach(a=>{
        if(a.getAttribute('href')==='#'+id)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current');
      });
    },{rootMargin:'-70px 0px -65% 0px',threshold:0});
    document.querySelectorAll('[data-toc]').forEach(node=>observer.observe(node));
  }
  requestAnimationFrame(followHash);
})();
