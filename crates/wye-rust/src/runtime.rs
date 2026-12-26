/// 没有给出结果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// 给的文字比契约里写的 `max` 长。
    TooLong,
    /// 算术出了范围，或者下标越界。几丁核对过不会发生；万一核对错了，也只是没有结果，不会崩。
    Broken,
}

/// 一段文字切成的一串：走到哪里切到哪里。
#[derive(Clone, Copy)]
pub struct Pieces<'a> {
    /// 还没切的部分；切完了就是 `None`。
    rest: Option<&'a str>,
    /// `None` 是按行切。
    sep: Option<&'a str>,
}

pub fn lines(text: &str) -> Pieces<'_> {
    Pieces { rest: Some(text), sep: None }
}

pub fn split<'a>(text: &'a str, sep: &'a str) -> Pieces<'a> {
    Pieces { rest: Some(text), sep: Some(sep) }
}

impl<'a> Iterator for Pieces<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        let rest = self.rest.take()?;
        let Some(sep) = self.sep else {
            // 一行都没有的文字是零行；最后一个换行后面不再算一行。
            if rest.is_empty() {
                return None;
            }
            let Some((line, more)) = rest.split_once('\n') else { return Some(rest) };
            self.rest = Some(more);
            return Some(line.strip_suffix('\r').unwrap_or(line));
        };
        // 空的分隔符不切。
        if sep.is_empty() {
            return Some(rest);
        }
        let Some((piece, more)) = rest.split_once(sep) else { return Some(rest) };
        self.rest = Some(more);
        Some(piece)
    }
}

pub fn nth<'a>(mut all: Pieces<'a>, n: i64) -> Option<&'a str> {
    all.nth(usize::try_from(n).ok()?)
}

/// 收成数组。比 `max` 个多就是 `None`：不悄悄只收前面几个。
pub fn collect<'a>(all: Pieces<'a>, max: i64) -> Option<Vec<&'a str>> {
    let max = usize::try_from(max).ok()?;
    let mut out = Vec::new();
    for piece in all {
        if out.len() == max {
            return None;
        }
        out.push(piece);
    }
    Some(out)
}

pub fn len<T>(all: &[T]) -> i64 {
    all.len() as i64
}

/// 取第 `i` 个成员。几丁核对过不会越界；万一核对错了，也只是没有结果，不会崩。
pub fn at<T: Clone>(all: &[T], i: i64) -> Result<T, Refused> {
    usize::try_from(i).ok().and_then(|i| all.get(i)).cloned().ok_or(Refused::Broken)
}

/// 文字的第 `i` 个字节。和数组的下标一样：几丁核对过不会越界，这里再看一眼。
pub fn byte(text: &str, i: i64) -> Result<i64, Refused> {
    usize::try_from(i).ok().and_then(|i| text.as_bytes().get(i)).map(|b| i64::from(*b)).ok_or(Refused::Broken)
}

/// 文字有多少字节。
pub fn bytes(text: &str) -> i64 {
    text.len() as i64
}

/// 从第 `start` 个字节起的 `len` 个字节。越出去了、切在半个字符上，都是 `None`。
pub fn substr(text: &str, start: i64, len: i64) -> Option<&str> {
    let start = usize::try_from(start).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    text.get(start..end)
}

pub fn neg(a: i64) -> Result<i64, Refused> {
    a.checked_neg().ok_or(Refused::Broken)
}

pub fn add(a: i64, b: i64) -> Result<i64, Refused> {
    a.checked_add(b).ok_or(Refused::Broken)
}

pub fn sub(a: i64, b: i64) -> Result<i64, Refused> {
    a.checked_sub(b).ok_or(Refused::Broken)
}

pub fn mul(a: i64, b: i64) -> Result<i64, Refused> {
    a.checked_mul(b).ok_or(Refused::Broken)
}

pub fn div(a: i64, b: i64) -> Result<i64, Refused> {
    a.checked_div(b).ok_or(Refused::Broken)
}

pub fn rem(a: i64, b: i64) -> Result<i64, Refused> {
    a.checked_rem(b).ok_or(Refused::Broken)
}
