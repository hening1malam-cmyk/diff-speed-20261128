// Latihan lokal diff-speed — implementasi Myers dari spesifikasi.
// Ditulis dari RULES.txt + header makefun-diff (spesifikasi) dan walkthrough
// Myers O(ND) di libritxt.org. BUKAN salinan reference implementation.
// Menjawab persis seperti makefun-diff 1.0.0 untuk input { old, new }.
//
// Spesifikasi yang dipenuhi:
//  - Baris dipotong setiap '\n' (satu-satunya pemisah); '\r' bagian dari baris;
//    baris terakhir tanpa '\n' tetap satu baris; dua baris sama hanya kalau
//    code unit-nya sama, '\n' (atau ketiadaannya) termasuk.
//  - Prefix umum dipertahankan, lalu suffix umum dari sisanya; di antaranya
//    Myers greedy: tiap diagonal k menyimpan jalur yang mencapai terjauh ke
//    teks lama; tie-break deletion-dulu; tidak ada pruning diagonal tepi;
//    snake mengikuti baris yang sama sejauh mungkin; jalur pertama yang
//    mencapai kedua ujung adalah script-nya.
//  - Patch: header "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I",
//    tiap hunk "@ os ol ns nl", baris '=' / '-' / '+', deletions sebelum
//    insertions dalam satu run, konteks 3 baris, run yang berjarak <= 6 baris
//    kept digabung dalam satu hunk. Baris tanpa newline ditulis dengan satu
//    lalu diikuti baris '%'. Teks identik: hanya baris header.
//
// Optimasi: baris di-intern ke id integer (Uint32Array) sehingga perbandingan
// di snake adalah perbandingan integer; V dan trace memakai typed arrays;
// tidak ada alokasi objek di loop panas.

const UNREACH = 0xffffffff;

/** Jawaban makefun-diff untuk satu case: patch sebagai satu string. */
export function run(input) {
  return diffPatch(input.old, input.new);
}

/** Potong teks jadi baris, tiap baris membawa '\n'-nya kecuali mungkin yang terakhir. */
function tokenize(text) {
  if (text === '') return [];
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  let n = 0;
  for (let i = 0; i < parts.length - 1; i++) lines[n++] = parts[i] + '\n';
  if (parts[parts.length - 1] !== '') lines[n++] = parts[parts.length - 1];
  lines.length = n;
  return lines;
}

/** Beri tiap baris berbeda satu id integer; baris yang sama (termasuk '\n'-nya) dapat id sama. */
function intern(oldLines, newLines) {
  const map = new Map();
  const oldIds = new Uint32Array(oldLines.length);
  const newIds = new Uint32Array(newLines.length);
  let next = 0;
  for (let i = 0; i < oldLines.length; i++) {
    const s = oldLines[i];
    let id = map.get(s);
    if (id === undefined) {
      id = next++;
      map.set(s, id);
    }
    oldIds[i] = id;
  }
  for (let j = 0; j < newLines.length; j++) {
    const s = newLines[j];
    let id = map.get(s);
    if (id === undefined) {
      id = next++;
      map.set(s, id);
    }
    newIds[j] = id;
  }
  return { oldIds, newIds };
}

function diffPatch(oldText, newText) {
  const oldLines = tokenize(oldText);
  const newLines = tokenize(newText);
  const N = oldLines.length;
  const M = newLines.length;
  const oldNoNL = N > 0 && !oldLines[N - 1].endsWith('\n');
  const newNoNL = M > 0 && !newLines[M - 1].endsWith('\n');

  const { oldIds, newIds } = intern(oldLines, newLines);

  // Prefix umum terpanjang, lalu suffix umum terpanjang dari sisanya.
  let p = 0;
  const pMax = N < M ? N : M;
  while (p < pMax && oldIds[p] === newIds[p]) p++;
  let s = 0;
  const sMax = (N - p) < (M - p) ? (N - p) : (M - p);
  while (s < sMax && oldIds[N - 1 - s] === newIds[M - 1 - s]) s++;

  const n = N - p - s;
  const m = M - p - s;

  // 0 = keep, 1 = delete (old) / insert (new). Default keep: prefix/suffix
  // dan snake tidak perlu ditandai, hanya deletion/insertion yang ditandai.
  const opOld = new Uint8Array(N);
  const opNew = new Uint8Array(M);
  if (n > 0 || m > 0) {
    myers(oldIds, p, n, newIds, p, m, opOld, opNew);
  }
  return render(oldLines, newLines, opOld, opNew, oldNoNL, newNoNL);
}

/**
 * Myers greedy pada bagian tengah: oldIds[p .. p+n), newIds[q .. q+m).
 * Menandai opOld/opNew untuk baris yang dihapus/disisipkan di bagian tengah.
 * V[k] = x terjauh pada diagonal k; trace menyimpan V tiap kedalaman d
 * (flat: trace[d*d + (k+d)/2]) untuk backtrack.
 *
 * Optimasi loop: diagonal tepi (k=-d, k=d) ditangani di luar loop dalam;
 * indeks V (vi) dan trace (ti) berjalan (bukan dihitung ulang per titik);
 * subarray dipakai supaya snake tidak menambah offset p/q; cek selesai
 * hanya pada diagonal ujung (k = n-m); trace dialokasi di muka untuk
 * D<=4096 (kasus generator D<=~4700) supaya tidak tumbuh sambil jalan.
 */
function myers(oldIds, p, n, newIds, q, m, opOld, opNew) {
  const oM = oldIds.subarray(p, p + n);
  const nM = newIds.subarray(q, q + m);
  const off = n + m;
  const V = new Int32Array(2 * off + 3);
  V.fill(-1);
  V[1 + off] = 0; // benih: sebelum d=0, jalur kosong berada di (0,0) via diagonal 1
  const kEnd = n - m;

  let trace = new Uint32Array((Math.min(off, 4096) + 1) * (Math.min(off, 4096) + 1));
  const ensureTrace = (d) => {
    const need = (d + 1) * (d + 1);
    if (need > trace.length) {
      let nc = trace.length;
      while (nc < need) nc *= 2;
      const nt = new Uint32Array(nc);
      nt.set(trace);
      trace = nt;
    }
  };

  let D = -1;
  outer: for (let d = 0; d <= n + m; d++) {
    ensureTrace(d);
    let ti = d * d;
    let vi = -d + off; // indeks V untuk k = -d
    // k = -d: hanya insertion (dari diagonal k+1).
    {
      const k = -d;
      const b = V[vi + 1];
      let x = -1;
      if (b !== -1 && b - k <= m) {
        x = b;
        let y = x - k;
        while (x < n && y < m && oM[x] === nM[y]) {
          x++;
          y++;
        }
      }
      V[vi] = x;
      trace[ti++] = x === -1 ? UNREACH : x;
      if (k === kEnd && x === n) {
        D = d;
        break outer;
      }
    }
    if (d > 0) {
      // Kasus umum: k = -d+2 .. d-2.
      for (let k = -d + 2; k <= d - 2; k += 2) {
        vi += 2;
        const a = V[vi - 1];
        const b = V[vi + 1];
        // Deletion mencapai x = a+1, insertion mencapai x = b; yang lebih
        // jauh ke teks lama menang, tie (a+1 === b) dimenangkan deletion.
        // Langkah yang melewati ujung teks bukan kandidat.
        const delValid = a !== -1 && a + 1 <= n;
        const insValid = b !== -1 && b - k <= m;
        let x = -1;
        if (delValid && (!insValid || a + 1 >= b)) x = a + 1;
        else if (insValid) x = b;
        if (x !== -1) {
          let y = x - k;
          while (x < n && y < m && oM[x] === nM[y]) {
            x++;
            y++;
          }
        }
        V[vi] = x;
        trace[ti++] = x === -1 ? UNREACH : x;
        if (k === kEnd && x === n) {
          D = d;
          break outer;
        }
      }
      // k = d: hanya deletion (dari diagonal k-1).
      {
        const k = d;
        vi += 2;
        const a = V[vi - 1];
        let x = -1;
        if (a !== -1 && a + 1 <= n) {
          x = a + 1;
          let y = x - k;
          while (x < n && y < m && oM[x] === nM[y]) {
            x++;
            y++;
          }
        }
        V[vi] = x;
        trace[ti++] = x === -1 ? UNREACH : x;
        if (k === kEnd && x === n) {
          D = d;
          break outer;
        }
      }
    }
  }
  if (D < 0) throw new Error('myers: tidak mencapai ujung');

  // Backtrack dari (n, m) pada diagonal k = n - m, kedalaman D.
  const traceAt = (d, kk) => {
    if (kk < -d || kk > d) return -1;
    const v = trace[d * d + (kk + d) / 2];
    return v === UNREACH ? -1 : v;
  };
  let x = n;
  let y = m;
  let k = n - m;
  for (let d = D; d >= 1; d--) {
    const a = traceAt(d - 1, k - 1);
    const b = traceAt(d - 1, k + 1);
    const delValid = a !== -1 && a + 1 <= n;
    const insValid = b !== -1 && b - k <= m;
    if (delValid && (!insValid || a + 1 >= b)) {
      // Deletion: baris lama ke-a (0-based, bagian tengah) terhapus.
      opOld[p + a] = 1;
      x = a;
      y = a - (k - 1);
      k = k - 1;
    } else {
      // Insertion: baris baru ke-(b-k-1) (0-based, bagian tengah) disisipkan.
      opNew[q + b - k - 1] = 1;
      x = b;
      y = b - (k + 1);
      k = k + 1;
    }
    // Snake dari titik setelah edit sampai (x,y) lama adalah baris keep;
    // op sudah default keep, jadi tidak perlu ditandai.
  }
  // Snake di kedalaman 0 (dari (0,0)) juga semuanya keep.
}

/** Tulis satu baris patch; baris tanpa newline ditulis dengan satu lalu diikuti '%'. */
function emitLine(out, op, content, noNL) {
  if (noNL) out.push(op + content + '\n%\n');
  else out.push(op + content);
}

/** Render patch dari opOld (0 keep / 1 delete) dan opNew (0 keep / 1 insert). */
function render(oldLines, newLines, opOld, opNew, oldNoNL, newNoNL) {
  const N = oldLines.length;
  const M = newLines.length;

  // Kumpulkan run perubahan: tiap run = {os, oe, ns, ne, del, ins}.
  const runs = [];
  let i = 0;
  let j = 0;
  while (i < N || j < M) {
    if (i < N && j < M && opOld[i] === 0 && opNew[j] === 0) {
      i++;
      j++;
      continue;
    }
    const rs = i;
    const js = j;
    let del = 0;
    let ins = 0;
    while ((i < N && opOld[i] === 1) || (j < M && opNew[j] === 1)) {
      while (i < N && opOld[i] === 1) {
        i++;
        del++;
      }
      while (j < M && opNew[j] === 1) {
        j++;
        ins++;
      }
    }
    runs.push({ os: rs, oe: i, ns: js, ne: j, del, ins });
  }

  // Gabung run yang berjarak <= 6 baris keep menjadi satu hunk.
  const hunks = [];
  let group = [];
  for (const r of runs) {
    if (group.length === 0) {
      group.push(r);
      continue;
    }
    const prev = group[group.length - 1];
    const gap = r.os - prev.oe; // baris keep di antara (sisi old == sisi new)
    if (gap <= 6) group.push(r);
    else {
      hunks.push(group);
      group = [r];
    }
  }
  if (group.length > 0) hunks.push(group);

  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    deleted += r.del;
    inserted += r.ins;
  }

  const out = [];
  out.push(`makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`);
  for (const g of hunks) {
    const first = g[0];
    const last = g[g.length - 1];
    const oStart = first.os - 3 < 0 ? 0 : first.os - 3;
    const oEnd = last.oe + 3 > N ? N : last.oe + 3;
    const nStart = first.ns - 3 < 0 ? 0 : first.ns - 3;
    const nEnd = last.ne + 3 > M ? M : last.ne + 3;
    out.push(`@ ${oStart + 1} ${oEnd - oStart} ${nStart + 1} ${nEnd - nStart}\n`);
    let a = oStart;
    let b = nStart;
    while (a < oEnd || b < nEnd) {
      if (a < oEnd && b < nEnd && opOld[a] === 0 && opNew[b] === 0) {
        emitLine(out, '=', oldLines[a], a === N - 1 && oldNoNL);
        a++;
        b++;
      } else {
        while (a < oEnd && opOld[a] === 1) {
          emitLine(out, '-', oldLines[a], a === N - 1 && oldNoNL);
          a++;
        }
        while (b < nEnd && opNew[b] === 1) {
          emitLine(out, '+', newLines[b], b === M - 1 && newNoNL);
          b++;
        }
      }
    }
  }
  return out.join('');
}
